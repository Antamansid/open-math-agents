import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A finite midpoint bound for distinct multiples, inspired by the
local progression-union argument of Chen and Korsky, arXiv:2607.26450v2, §2.
We use all hits, count paths in each direction and bound the doubled
residues directly by divisor multiplicities at twice the interval length.
-/
namespace MidpointHall
open Finset

def energy (U : Finset ℕ) (f g : ℕ → ℕ) :=
  ((U ×ˢ U).filter fun z => f z.1 = g z.2).card

lemma fibres (U : Finset ℕ) (f g : ℕ → ℕ) (S : Finset ℕ)
    (hf : ∀ i ∈ U, f i ∈ S) :
    energy U f g =
    ∑ i ∈ S, (U.filter fun x => f x = i).card * (U.filter fun y => g y = i).card := by
  have he : energy U f g = ∑ x ∈ U, (U.filter fun y => g y = f x).card := by
    simp only [energy, card_filter, sum_product]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [eq_comm (a := f x)]
  rw [he, ← sum_fiberwise_of_maps_to hf]
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma cross (U : Finset ℕ) (f g : ℕ → ℕ) :
    2 * energy U f g ≤ energy U f f + energy U g g := by
  let S := U.image f ∪ U.image g
  have hf : ∀ i ∈ U, f i ∈ S := fun i h => mem_union_left _ (mem_image_of_mem f h)
  have hg : ∀ i ∈ U, g i ∈ S := fun i h => mem_union_right _ (mem_image_of_mem g h)
  rw [fibres U f g S hf, fibres U f f S hf, fibres U g g S hg, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sq, ← sq, ← mul_assoc]
  exact two_mul_le_add_sq _ _

lemma diagonal {U V : Finset ℕ} (f : ℕ → ℕ → ℕ) (K : ℕ)
    (hc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (V.filter fun d => f d x = f d y).card ≤ K) :
    (∑ d ∈ V, energy U (f d) (f d)) ≤ U.card * (V.card + U.card * K) := by
  have h : (∑ d ∈ V, energy U (f d) (f d)) =
      ∑ x ∈ U, ∑ y ∈ U, (V.filter fun d => f d x = f d y).card := by
    simp only [energy, card_filter, sum_product]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  calc
    _ ≤ ∑ y ∈ U, ((if x = y then V.card else 0) + K) := by
      apply sum_le_sum
      intro y hy
      by_cases he : x = y
      · simp [he]
      · simpa [he] using hc x hx y hy he
    _ = _ := by rw [sum_add_distrib]; simp [hx]

lemma count {U V : Finset ℕ} (q : ℕ)
    (h : U.card ≤ V.card) (hg : ∀ d ∈ V, q ≤ (U.filter (d ∣ ·)).card) :
    V.card * q^2 ≤ ∑ u ∈ U, (V.filter (· ∣ u)).card ^ 2 := by
  have hl : V.card * q ≤ ∑ u ∈ U, (V.filter (· ∣ u)).card := by
    rw [← smul_eq_mul, ← sum_const]
    apply le_trans (sum_le_sum hg)
    simp only [card_filter]
    exact le_of_eq sum_comm
  have ha : 2*q * (∑ u ∈ U, (V.filter (· ∣ u)).card) ≤
      U.card * q^2 + ∑ u ∈ U, (V.filter (· ∣ u)).card ^ 2 := by
    rw [mul_sum, ← smul_eq_mul U.card, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro u _
    exact two_mul_le_add_sq _ _
  nlinarith [Nat.mul_le_mul_right (q^2) h, Nat.mul_le_mul_left (2*q) hl]

def paths (U : Finset ℕ) (u : ℕ) :=
  (U ×ˢ U).filter fun z => 2 * z.1 = u + z.2 ∧ z.1 ≠ z.2

lemma paths_upper (U : Finset ℕ) (d : ℕ) :
    (∑ u ∈ U.filter (d ∣ ·), (paths U u).card) ≤
      energy U (fun x => (2*x)%d) (fun y => y%d) := by
  let Z := (U ×ˢ U).filter fun z => (2*z.1)%d = z.2%d
  apply le_trans _ (show (∑ _z ∈ Z, 1) ≤ energy U (fun x => (2*x)%d) (fun y => y%d)
    by simp [energy, Z])
  rw [← card_eq_sum_ones]
  apply le_trans _ (card_filter_le Z (fun z => 2*z.1-z.2 ∈ U.filter (d ∣ ·)))
  rw [← sum_card_fiberwise_eq_card_filter Z (U.filter (d ∣ ·)) (fun z => 2*z.1-z.2)]
  apply sum_le_sum
  intro u hu
  apply card_le_card
  intro z hz
  obtain ⟨hm, he, _⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm, ?_⟩, by omega⟩
  rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (mem_filter.mp hu).2, zero_add, Nat.mod_mod]

lemma upper_all (U V : Finset ℕ) (K : ℕ)
    (hc : ∀ a : ℕ, 1 ≤ a → a ≤ 2 → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (V.filter fun d => (a*x)%d = (a*y)%d).card ≤ K) :
    (∑ u ∈ U, (V.filter (· ∣ u)).card * (paths U u).card) ≤ U.card * (V.card + U.card * K) := by
  let f := fun d x : ℕ => (2*x)%d
  let g := fun d y : ℕ => y%d
  have hh : (∑ u ∈ U, (V.filter (· ∣ u)).card * (paths U u).card) =
      ∑ d ∈ V, ∑ u ∈ U.filter (d ∣ ·), (paths U u).card := by
    simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul, sum_filter]
    exact sum_comm
  rw [hh]
  apply le_trans (sum_le_sum (fun d _ => paths_upper U d))
  have hg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (V.filter fun d => g d x = g d y).card ≤ K := by
    simpa [g] using hc 1 le_rfl (by decide)
  have he := sum_le_sum (s := V) (fun d _ => cross U (f d) (g d))
  rw [← mul_sum, sum_add_distrib] at he
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [two_mul (U.card * _)]
  exact he.trans (Nat.add_le_add (diagonal f K (hc 2 (by decide) le_rfl)) (diagonal g K hg))

lemma many_paths {U : Finset ℕ} {u r H d t : ℕ} (hd : 0 < d) (hu : d ∣ u)
    (hi : u ∈ Icc (r+1) (r+H)) (hr : 4*t*d < H)
    (hc : ∀ z ∈ Icc (r+1) (r+H), d ∣ z → z ∈ U) :
    t ≤ ((paths U u).filter fun z => d ∣ z.1 ∧ d ∣ z.2).card := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  let f := fun j : ℕ => if r + 2*t*d < u then (u-j*d, u-2*(j*d)) else
    (u+j*d, u+2*(j*d))
  have hm (j : ℕ) (hj : j ∈ Icc 1 t) :
      0 < j*d ∧ j*d ≤ t*d := by
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    exact ⟨Nat.mul_pos a hd, Nat.mul_le_mul_right d b⟩
  have ht : t = (Icc 1 t).card := by simp
  rw [ht]
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hp,hq⟩ := hm j hj
    have h1 := dvd_mul_left d j
    have h2 := dvd_mul_of_dvd_right h1 2
    rw [mul_assoc] at hr
    unfold f
    split <;> rename_i h
    · rw [mul_assoc] at h
      have ha := Nat.dvd_sub hu h1
      have hb := Nat.dvd_sub hu h2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hc _ (mem_Icc.mpr
        ⟨by omega,by omega⟩) ha, hc _ (mem_Icc.mpr ⟨by omega,by omega⟩) hb⟩,
          by dsimp; omega, by dsimp; omega⟩,ha,hb⟩
    · rw [mul_assoc] at h
      have ha := dvd_add hu h1
      have hb := dvd_add hu h2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hc _ (mem_Icc.mpr
        ⟨by omega,by omega⟩) ha, hc _ (mem_Icc.mpr ⟨by omega,by omega⟩) hb⟩,
          by dsimp; omega, by dsimp; omega⟩,ha,hb⟩
  · intro i hi j hj he
    have h1 := hm i hi
    have h2 := hm j hj
    apply Nat.eq_of_mul_eq_mul_right hd
    have heq := congrArg Prod.fst he
    unfold f at heq
    split at heq <;> rename_i h <;> rw [mul_assoc] at h <;> dsimp at heq <;> omega

lemma many_hits {U : Finset ℕ} (r n q d : ℕ) (hd : 0 < d) (hn : d ≤ n)
    (hc : ∀ z ∈ Icc (r+1) (r+n*q), d ∣ z → z ∈ U) :
    q ≤ (U.filter (d ∣ ·)).card := by
  let f := fun j => (r / d + j) * d
  rw [show q = (Icc 1 q).card by simp]
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hl,hh⟩ := mem_Icc.mp hj
    have hu := Nat.mul_le_mul hh hn
    have he := Nat.mod_add_div r d
    rw [mul_comm d] at he
    have h1 := Nat.mod_lt r hd
    have h2 := Nat.mul_le_mul_right d hl
    rw [one_mul] at h2
    have hm : f j ∈ Icc (r+1) (r+n*q) := by
      unfold f
      rw [add_mul, mul_comm n]
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_filter.mpr ⟨hc _ hm (dvd_mul_left _ _),dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hd he)

lemma collision {U V : Finset ℕ} {r H K : ℕ} (hi : U ⊆ Icc (r+1) (r+H))
    (hk : ∀ z : ℕ, 0 < z → z ≤ 2*H → z.divisors.card ≤ K)
    (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) (hne : x ≠ y) :
    (V.filter fun d => (a*x)%d = (a*y)%d).card ≤ K := by
  have aux (b c : ℕ) (hb : b ∈ U) (hc : c ∈ U) (h : b < c) :
      (V.filter fun d => (a*b)%d = (a*c)%d).card ≤ K := by
    have hl := (mem_Icc.mp (hi hb)).1
    have hu := (mem_Icc.mp (hi hc)).2
    have h1 := Nat.mul_lt_mul_of_pos_left h ha
    have h2 : a*c - a*b ≤ 2*H := by
      rw [← Nat.mul_sub_left_distrib]
      exact Nat.mul_le_mul ha' (by omega)
    apply le_trans _ (hk _ (by omega) h2)
    apply card_le_card
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' h1.le).mp (mem_filter.mp hd).2,by omega⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux x y hx hy h
  · apply le_trans _ (aux y x hy hx h)
    exact card_le_card fun _ hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.symm⟩

theorem cubic (r n q t K : ℕ) (V : Finset ℕ) (hv : V.Nonempty)
    (hd : ∀ d ∈ V, 1 ≤ d ∧ d ≤ n) (ht : 4*t < q)
    (hk : ∀ z : ℕ, 0 < z → z ≤ 2*(n*q) → z.divisors.card ≤ K)
    (hs : ((Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ V, d ∣ y)).card ≤ V.card) :
    q^2 * t ≤ K * (1 + K) * V.card := by
  let U := (Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ V, d ∣ y)
  have hi : U ⊆ Icc (r+1) (r+n*q) := filter_subset _ _
  have close (d) (h : d ∈ V) (z) (hz : z ∈ Icc (r+1) (r+n*q)) (hdz : d ∣ z) :
      z ∈ U := mem_filter.mpr ⟨hz,d,h,hdz⟩
  have hh : ∀ d ∈ V, q ≤ (U.filter (d ∣ ·)).card :=
    fun d h => many_hits r n q d (hd d h).1 (hd d h).2 (close d h)
  have hc := collision (V := V) hi hk
  let D := fun u => (V.filter (· ∣ u)).card
  have hpaths (u : ℕ) (hu : u ∈ U) : D u * t ≤ (paths U u).card * K := by
    apply card_mul_le_card_mul (fun d z => d ∣ z.1 ∧ d ∣ z.2)
    · intro d hm
      obtain ⟨h,hh'⟩ := mem_filter.mp hm
      have hroom : 4*t*d < n*q := by
        rw [mul_comm n]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (hd d h).1)
          (Nat.mul_le_mul_left q (hd d h).2)
      exact many_paths (hd d h).1 hh' (hi hu) hroom (close d h)
    · intro z hz
      obtain ⟨hm, _, hne⟩ := mem_filter.mp hz
      have h := hc 1 le_rfl (by decide) _ (mem_product.mp hm).1 _ (mem_product.mp hm).2 hne
      simp only [one_mul] at h
      apply le_trans _ h
      apply card_le_card
      intro d hd'
      obtain ⟨h0,h1,h2⟩ := mem_filter.mp hd'
      exact mem_filter.mpr ⟨(mem_filter.mp h0).1, by
        rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hv)
  change U.card ≤ V.card at hs
  calc
    _ = V.card * q^2 * t := by ring
    _ ≤ (∑ u ∈ U, D u ^ 2) * t := Nat.mul_le_mul_right t (count q hs hh)
    _ ≤ (∑ u ∈ U, D u * (paths U u).card) * K := by
      rw [sum_mul, sum_mul]
      apply sum_le_sum
      intro u hu
      rw [sq, mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (hpaths u hu)
    _ ≤ U.card * (V.card + U.card * K) * K := Nat.mul_le_mul_right _ (upper_all U V K hc)
    _ ≤ V.card * (V.card + V.card * K) * K := by gcongr
    _ = _ := by ring

end MidpointHall

open OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1
open Finset Filter

theorem MidpointHall.large :
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    ∀ (r : ℕ) (V : Finset ℕ), V.Nonempty →
      (∀ d ∈ V, 1 ≤ d ∧ d ≤ n) →
      ((Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ V, d ∣ y)).card ≤ V.card →
      (n:ℝ)^(3*δ-ε) ≤ V.card := by
  intro δ hd hu ε he
  have ht (x : ℝ) (hx : 0 < x) : Tendsto (fun n : ℕ => (n:ℝ)^x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, (ht δ hd).eventually_ge_atTop 16,
    (ht (ε/2) (by positivity)).eventually_ge_atTop 128,
    DivisorGrowth.uniform (ε/4) (by positivity)] with n hn h16 h128 hdiv
  intro q r V hv hV hc
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  let K := ⌊(n:ℝ)^(ε/4)⌋₊
  let t := (q-1)/4
  have hq : (q:ℝ) ≤ (n:ℝ)^δ := Nat.floor_le (by positivity)
  have hq' : (n:ℝ)^δ < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hq8 : 8 ≤ q := by exact_mod_cast (show (8:ℝ) ≤ q by linarith)
  have hqn : q ≤ n := by
    exact_mod_cast hq.trans (show (n:ℝ)^δ ≤ n by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show δ ≤ 1 by linarith))
  have hk (z : ℕ) (hz : 0 < z) (hu' : z ≤ 2*(n*q)) : z.divisors.card ≤ K := by
    apply Nat.le_floor
    apply hdiv z hz
    exact hu'.trans ((Nat.mul_le_mul hn (Nat.mul_le_mul_left n hqn)).trans_eq (by ring))
  have a : (q:ℝ)^2 * t ≤ (K:ℝ) * (1+K) * V.card := by
    exact_mod_cast MidpointHall.cubic r n q t K V hv hV (by unfold t; omega) hk hc
  have b : (n:ℝ)^δ ≤ 2*q := by linarith
  have c : (n:ℝ)^δ ≤ 16*t := by
    have h : q ≤ 8*t := by unfold t; omega
    linarith [show (q:ℝ) ≤ 8*t by exact_mod_cast h]
  have d : (n:ℝ)^(3*δ) ≤ 64 * ((q:ℝ)^2 * t) := by
    rw [show 3*δ = δ+δ+δ by ring, Real.rpow_add hn0, Real.rpow_add hn0]
    nlinarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) c
      (by positivity) (by positivity)]
  have k1 : (K:ℝ) ≤ (n:ℝ)^(ε/4) := Nat.floor_le (by positivity)
  have k2 : (1:ℝ) ≤ (n:ℝ)^(ε/4) := Real.one_le_rpow hn1 (by positivity)
  have k3 : (K:ℝ) * (1+K) ≤ 2 * (n:ℝ)^(ε/2) := by
    rw [show ε/2 = ε/4 + ε/4 by ring, Real.rpow_add hn0]
    nlinarith only [mul_le_mul k1 (show 1 + (K:ℝ) ≤ 2*(n:ℝ)^(ε/4) by linarith)
      (by positivity) (by positivity)]
  rw [Real.rpow_sub hn0]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 64 * ((K:ℝ) * (1+K) * V.card) := d.trans (by gcongr)
    _ ≤ 64 * ((2 * (n:ℝ)^(ε/2)) * V.card) := by gcongr
    _ = (V.card:ℝ) * (128 * (n:ℝ)^(ε/2)) := by ring
    _ ≤ (V.card:ℝ) * ((n:ℝ)^(ε/2) * (n:ℝ)^(ε/2)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn0, add_halves]

/-- For every positive exponent loss, an interval of
n * floor(n^(1/3+loss)) consecutive integers eventually suffices, uniformly
in its starting point. This is the exponent consequence of Chen-Korsky,
not the full near-linear conjecture. -/
theorem MidpointHall.matching (δ : ℝ) (hd : 1/3 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    ∃ a : Fin n → ℕ, Function.Injective a ∧
      ∀ i, r < a i ∧ a i ≤ r+n*⌊(n:ℝ)^δ⌋₊ ∧ (i.val+1) ∣ a i := by
  classical
  let η := min δ (5/12)
  have he : 1/3 < η := lt_min hd (by norm_num)
  have hu : η < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let ε := (3*η-1)/2
  have hp : 0 < ε := by unfold ε; linarith
  filter_upwards [MidpointHall.large η (by linarith) hu ε hp,
    eventually_gt_atTop 1] with n hn h1
  intro r
  let q := ⌊(n:ℝ)^η⌋₊
  let I := Icc (r+1) (r+n*q)
  let v := fun i : Fin n => i.val+1
  let T := fun i : Fin n => I.filter (v i ∣ ·)
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have hreal : (1:ℝ) < n := by exact_mod_cast h1
  have hH (t : Finset (Fin n)) : t.card ≤ (t.biUnion T).card := by
    by_contra! h
    let V := t.image v
    have hc : V.card = t.card := card_image_of_injective t hv
    have hs : V ⊆ Icc 1 n := by
      intro d h'
      obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      exact mem_Icc.mpr ⟨Nat.succ_pos _,i.isLt⟩
    have hn' : V.card ≤ n := by simpa using card_le_card hs
    have hl := hn r V (card_pos.mp (by omega)) (fun d a => mem_Icc.mp (hs a))
    have ht : (I.filter fun y => ∃ d ∈ V, d ∣ y) ⊆ t.biUnion T := by
      intro y hy
      obtain ⟨hi,d,hd',hdy⟩ := mem_filter.mp hy
      obtain ⟨i,hm,rfl⟩ := mem_image.mp hd'
      exact mem_biUnion.mpr ⟨i,hm,mem_filter.mpr ⟨hi,hdy⟩⟩
    have hx : (n:ℝ) < (n:ℝ)^(3*η-ε) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hreal
        (show 1 < 3*η-ε by unfold ε; linarith)
    exact hx.not_ge ((hl ((card_le_card ht).trans (h.le.trans_eq hc.symm))).trans
      (by exact_mod_cast hn'))
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hH
  refine ⟨a,ha,?_⟩
  intro i
  obtain ⟨hi,hv'⟩ := mem_filter.mp (hm i)
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  have hm' : q ≤ ⌊(n:ℝ)^δ⌋₊ := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hreal.le (min_le_left _ _))
  exact ⟨hl,hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n hm') r),hv'⟩

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := MidpointHall.large
