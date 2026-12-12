import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3_H1_R1
/-! Width-four square sieve for the sextic family in the reduction.
Source of the sextic: @LautaroPetaccio, LTS desk, Erdos727.erdos_727.R1.H4.
-/
namespace QuadSieve

open Finset Filter
open scoped Classical

def poly (y : ℕ) := 266617069739736572 + y * (748131223098240144 +
        874693860817645620*y + 545422205045376000*y^2 +
        191307408420240000*y^3 + 35787321970560000*y^4 + 2789427520800000*y^5)

def W (n : ℕ) := (n+1)*(n+2)*(n+3)*(n+4)

def forms : Finset (ℕ × ℕ) :=
  {(3,76),(3,34),(3,10),(3,40),(6,31),(0,31),
   (3,4),(3,46),(3,70),(3,64),(6,19),(0,19)}

def u (i : ℕ × ℕ) (y : ℕ) := (3461+i.1) + 1620*y

def q (i : ℕ × ℕ) (y : ℕ) := (u i y)^2 - i.2

def res (i j : ℕ × ℕ) : ℤ :=
  let d := (i.1 : ℤ) - j.1
  ((i.2 : ℤ) - j.2 - d^2)^2 - 4*d^2*j.2

theorem data : ∀ i ∈ forms, i.1 ≤ 6 ∧ 0 < i.2 ∧ i.2 ≤ 76 ∧
    (∃ d ∈ range 11, 0 < d ∧ d ∣ q i 0 ∧ q i 0 / d < 2000000) := by
  decide +kernel

theorem bound : ∀ i ∈ forms, ∀ j ∈ forms, i ≠ j →
    0 < (res i j).natAbs ∧ (res i j).natAbs < 2000000 := by
  decide +kernel

theorem big {i : ℕ × ℕ} (hi : i ∈ forms) (y : ℕ) : i.2 < (u i y)^2 := by
  have := (data i hi).2.2.1
  exact lt_of_lt_of_le (show i.2 < 3461^2 by omega) (Nat.pow_le_pow_left (by unfold u; omega) 2)

theorem reduce {i : ℕ × ℕ} (hi : i ∈ forms) {y m : ℕ} (h : m ∣ q i y) :
    u i y ^ 2 ≡ i.2 [MOD m] :=
  (Nat.modEq_iff_dvd' (big hi y).le).mpr h |>.symm

theorem single {p : ℕ} (cut : 2000000 < p) {i j : ℕ × ℕ}
    (hi : i ∈ forms) (hj : j ∈ forms) {y : ℕ} (si : p ∣ q i y) (sj : p ∣ q j y) :
    i = j := by
  by_contra ne
  obtain ⟨pos,cap⟩ := bound i hi j hj ne
  have ea := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (reduce hi si)
  have eb := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (reduce hj sj)
  let d := (i.1 : ZMod p) - j.1
  let z := (u j y : ZMod p)
  have eq : (u i y : ZMod p) = z + d := by
    unfold z d u
    push_cast
    ring
  rw [Nat.cast_pow,eq] at ea
  rw [Nat.cast_pow] at eb
  change z^2 = (j.2 : ZMod p) at eb
  have hr : (res i j : ZMod p) = 0 := by
    unfold res
    dsimp only
    push_cast
    rw [← ea,← eb]
    unfold d
    ring
  have div := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr)
  exact (not_le_of_gt (cap.trans cut)) (Nat.le_of_dvd pos div)

theorem constant {p : ℕ} (hp : p.Prime) (cut : 2000000 < p)
    {i : ℕ × ℕ} (hi : i ∈ forms) : ¬ p ∣ q i 0 := by
  obtain ⟨d,hd,pos,div,cap⟩ := (data i hi).2.2.2
  have hq : 0 < q i 0 := Nat.sub_pos_of_lt (big hi 0)
  have hpos : 0 < q i 0 / d := Nat.div_pos (Nat.le_of_dvd hq div) pos
  intro h
  have h' : p ∣ d * (q i 0 / d) := by rwa [Nat.mul_div_cancel' div]
  rcases hp.dvd_mul.mp h' with l|r
  · have := Nat.le_of_dvd pos l
    have := mem_range.mp hd
    omega
  · exact (not_le_of_gt (cap.trans cut)) (Nat.le_of_dvd hpos r)

theorem splitSquare {p y : ℕ} (hp : p.Prime) (cut : 2000000 < p)
    (div : p^2 ∣ ∏ i ∈ forms, q i y) : ∃ i ∈ forms, p^2 ∣ q i y := by
  have pd : p ∣ ∏ i ∈ forms, q i y := dvd_trans (dvd_pow (dvd_refl _) (by decide)) div
  have ex : ∃ i ∈ forms, p ∣ q i y := by
    by_contra! h
    exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
      fun i hi => hp.coprime_iff_not_dvd.mpr (h i hi))) pd
  obtain ⟨i,hi,h⟩ := ex
  have co : p.Coprime (∏ j ∈ forms.erase i, q j y) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact hp.coprime_iff_not_dvd.mpr fun e => ne (single cut mem hi e h)
  rw [← mul_prod_erase _ _ hi] at div
  exact ⟨i,hi,(co.pow_left 2).dvd_of_dvd_mul_right div⟩

theorem expand {i : ℕ × ℕ} (hi : i ∈ forms) (y : ℕ) :
    q i y = q i 0 + 2*(3461+i.1)*(1620*y) + (1620*y)^2 := by
  have h := big hi 0
  simp only [u,mul_zero,add_zero] at h
  simp only [q,u,mul_zero,add_zero]
  rw [add_sq]
  omega

set_option maxHeartbeats 1600000 in
theorem product (y : ℕ) : (∏ i ∈ forms, q i y) = 6480^4 * W (poly y) := by
  have e (i : ℕ × ℕ) (h : i ∈ forms) := expand h y
  have e1 : q (3,76) y * q (3,34) y * q (3,10) y = 6480 * (poly y + 1) := by
    rw [e (3,76) (by decide),e (3,34) (by decide),e (3,10) (by decide)]
    norm_num [poly,q,u]
    ring
  have e2 : q (3,40) y * q (6,31) y * q (0,31) y = 6480 * (poly y + 2) := by
    rw [e (3,40) (by decide),e (6,31) (by decide),e (0,31) (by decide)]
    norm_num [poly,q,u]
    ring
  have e3 : q (3,4) y * q (3,46) y * q (3,70) y = 6480 * (poly y + 3) := by
    rw [e (3,4) (by decide),e (3,46) (by decide),e (3,70) (by decide)]
    norm_num [poly,q,u]
    ring
  have e4 : q (3,64) y * q (6,19) y * q (0,19) y = 6480 * (poly y + 4) := by
    rw [e (3,64) (by decide),e (6,19) (by decide),e (0,19) (by decide)]
    norm_num [poly,q,u]
    ring
  calc
    _ = (q (3,76) y * q (3,34) y * q (3,10) y) *
        (q (3,40) y * q (6,31) y * q (0,31) y) *
        (q (3,4) y * q (3,46) y * q (3,70) y) *
        (q (3,64) y * q (6,19) y * q (0,19) y) := by
      unfold forms
      repeat rw [prod_insert (by decide)]
      rw [prod_singleton]
      ac_rfl
    _ = _ := by rw [e1,e2,e3,e4]; unfold W; ring

theorem scale {p M t : ℕ} (hp : p.Prime) (cut : 2000000 < p)
    {i : ℕ × ℕ} (hi : i ∈ forms) (ht : p^2 ∣ q i (M*t)) :
    p.Coprime (1620*M) := by
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨hp.coprime_iff_not_dvd.mpr fun h => ?_,hp.coprime_iff_not_dvd.mpr fun h => ?_⟩
  · have := Nat.le_of_dvd (by decide : 0 < 1620) h
    omega
  · have e : M*t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)
    have qe : q i (M*t) ≡ q i 0 [MOD p] := by
      exact Nat.ModEq.sub_right (big hi _).le (big hi 0).le
        (((e.mul_left 1620).add_left (3461+i.1)).pow 2)
    exact constant hp cut hi ((qe.dvd_iff (dvd_refl _)).mp
      (dvd_trans (dvd_pow (dvd_refl _) (by decide)) ht))

theorem lift {p M t s : ℕ} (hp : p.Prime) (cut : 2000000 < p)
    {i : ℕ × ℕ} (hi : i ∈ forms) (ht : p^2 ∣ q i (M*t)) (hs : p^2 ∣ q i (M*s))
    (eq : u i (M*t) ≡ u i (M*s) [MOD p]) :
    t ≡ s [MOD p^2] := by
  let a := u i (M*t)
  let b := u i (M*s)
  have pd : p ∣ p^2 := dvd_pow (dvd_refl _) (by decide)
  have ea : a^2 ≡ i.2 [MOD p^2] := reduce hi ht
  have eb : b^2 ≡ i.2 [MOD p^2] := reduce hi hs
  have na : ¬ p ∣ a := by
    intro d
    have div := (ea.dvd_iff pd).mp (dvd_pow d (by decide))
    have := Nat.le_of_dvd (data i hi).2.1 div
    have := (data i hi).2.2.1
    omega
  have co : p.Coprime (a+b) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro div
    have h : p ∣ a + a := ((eq.symm.add_left a).dvd_iff (dvd_refl p)).mp div
    rw [← two_mul] at h
    rcases hp.dvd_mul.mp h with he|he
    · have := Nat.le_of_dvd (by decide : 0 < 2) he
      omega
    · exact na he
  have e : (a+b)*a ≡ (a+b)*b [MOD p^2] := by
    rw [show (a+b)*a = a^2+a*b by ring, show (a+b)*b = b^2+a*b by ring]
    exact (ea.trans eb.symm).add_right _
  have f : a ≡ b [MOD p^2] := Nat.ModEq.cancel_left_of_coprime (co.pow_left 2) e
  apply Nat.ModEq.cancel_left_of_coprime ((scale hp cut hi ht).pow_left 2)
  rw [mul_assoc,mul_assoc]
  exact Nat.ModEq.add_left_cancel' (3461+i.1) f

def bad (M N p : ℕ) (i : ℕ × ℕ) := (range N).filter (fun t => p^2 ∣ q i (M*t))

theorem localBound {p : ℕ} (M N : ℕ) (hp : p.Prime) (cut : 2000000 < p)
    {i : ℕ × ℕ} (hi : i ∈ forms) : (bad M N p i).card ≤ 2*(N / p^2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let U (t : ℕ) : ZMod p := (u i (M*t) : ZMod p)
  by_cases ne : (bad M N p i).Nonempty
  · obtain ⟨z,hz⟩ := ne
    have sq (t : ℕ) (h : t ∈ bad M N p i) : U t ^ 2 = (i.2 : ZMod p) := by
      unfold U
      rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
      exact (reduce hi (mem_filter.mp h).2).of_dvd (dvd_pow (dvd_refl _) (by decide))
    let S : Finset (ZMod p) := {U z,-U z}
    have size : S.card ≤ 2 := by
      simpa using card_insert_le (U z) ({-U z} : Finset (ZMod p))
    apply le_trans _ (show (S ×ˢ range (N/p^2+1)).card ≤ 2*(N/p^2+1) by
      rw [card_product,card_range]; exact Nat.mul_le_mul_right _ size)
    apply card_le_card_of_injOn (fun t => (U t,t / p^2))
    · intro t ht
      have e := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq t ht).trans (sq z hz).symm)
      have lo := mem_range.mp (mem_filter.mp ht).1
      exact mem_product.mpr ⟨by simpa [S] using e,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right lo.le))⟩
    · intro t ht s hs e
      have eu : U t = U s := congrArg Prod.fst e
      have ed : t / p^2 = s / p^2 := congrArg Prod.snd e
      have em : t % p^2 = s % p^2 := lift hp cut hi (mem_filter.mp ht).2
        (mem_filter.mp hs).2 ((ZMod.natCast_eq_natCast_iff _ _ _).mp eu)
      have h := Nat.mod_add_div t (p^2)
      rw [ed,em,Nat.mod_add_div] at h
      exact h.symm
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

theorem step (N p : ℕ) (h : 2 ≤ p) : N / p^2 + N / p ≤ N / (p-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  have he : (N / p) * p * (p-1) ≤ N * (p-1) :=
    Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hf : (N / p^2) * ((p-1)*p) ≤ N :=
    (Nat.mul_le_mul_left _ (show (p-1)*p ≤ p^2 by
      rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans (Nat.div_mul_le_self _ _)
  calc
    _ = (N / p^2) * ((p-1)*p) + (N / p) * p * (p-1) := by ring
    _ ≤ N + N * (p-1) := Nat.add_le_add hf he
    _ = N * p := by rw [Nat.mul_sub_left_distrib,mul_one]; have := Nat.le_mul_of_pos_right N (by omega : p > 0); omega

theorem tail (N L : ℕ) (h : 2000001 ≤ L) :
    (∑ p ∈ Ico 2000001 L, N / p^2) + N / (L-1) ≤ N / 2000000 := by
  induction L, h using Nat.le_induction with
  | base => simp
  | succ L h ih =>
    rw [sum_Ico_succ_top h,Nat.add_sub_cancel]
    have := step N L (by omega)
    omega

def primes (B : ℕ) := B.primesLE.filter fun p => 2000000 < p

theorem cost (N B : ℕ) :
    (∑ p ∈ primes B, (N/p^2+1)) ≤ N/2000000 + B.primeCounting := by
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  refine Nat.add_le_add ?_ ?_
  · have sub : primes B ⊆ Ico 2000001 (B+2000001) := by
      intro p hp
      obtain ⟨hb,hl⟩ := mem_filter.mp hp
      have := (Nat.mem_primesLE.mp hb).1
      exact mem_Ico.mpr ⟨hl,by omega⟩
    exact (sum_le_sum_of_subset sub).trans
      ((Nat.le_add_right _ _).trans (tail N (B+2000001) (by omega)))
  · rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_filter_le _ _

theorem fewPrimes (C : ℕ) (hc : 0 < C) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 48000 * (C*N).primeCounting ≤ N := by
  have large := (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (48000*(Real.log 4 + 1)*(C:ℝ))))
  obtain ⟨K,hK⟩ := (eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)).and
        (large.and (eventually_gt_atTop 1)))))
  refine ⟨K,fun N hN => ?_⟩
  obtain ⟨e,g,h⟩ := hK (C*N) (hN.trans (Nat.le_mul_of_pos_left N hc))
  rw [Nat.floor_natCast] at e
  have v := (le_div_iff₀ (Real.log_pos h)).mp e
  have vp : 0 < Real.log 4 + 1 := by have := Real.log_pos (by norm_num : (1:ℝ) < 4); linarith
  have vp' : 0 < (Real.log 4 + 1)*(C:ℝ) := by positivity
  have w := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (C*N).primeCounting)).trans v
  rw [Nat.cast_mul] at w
  have result : (48000:ℝ) * ((C*N).primeCounting:ℝ) ≤ (N:ℝ) := by
    apply (mul_le_mul_iff_right₀ vp').mp
    convert w using 1 <;> ring
  exact_mod_cast result

theorem unionBound (M N B : ℕ) :
    ((primes B).biUnion fun p => forms.biUnion (bad M N p)).card ≤
      24*(N/2000000 + B.primeCounting) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ p ∈ primes B, 24 * (N/p^2 + 1) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hb,cut⟩ := mem_filter.mp hp
      apply card_biUnion_le.trans
      have count : forms.card = 12 := by decide
      have e := sum_le_sum (s := forms) (f := fun i => (bad M N p i).card)
        (g := fun _ => 2 * (N/p^2 + 1)) (fun _ hi =>
          localBound M N (Nat.mem_primesLE.mp hb).2 cut hi)
      rw [sum_const,smul_eq_mul,count] at e
      omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 24 (cost N B)

theorem cover (M N : ℕ) :
    ((range N).filter fun t => ∃ p : ℕ, p.Prime ∧ 2000000 < p ∧ p^2 ∣ W (poly (M*t))) ⊆
      (primes ((3468+1620*M)*N)).biUnion fun p => forms.biUnion (bad M N p) := by
  intro t ht
  obtain ⟨ht,p,hp,cut,div⟩ := mem_filter.mp ht
  have full : p^2 ∣ ∏ i ∈ forms, q i (M*t) := by
    rw [product]
    exact dvd_mul_of_dvd_right div _
  obtain ⟨i,hi,hq⟩ := splitSquare hp cut full
  have e : p^2 ≤ u i (M*t)^2 :=
    (Nat.le_of_dvd (show 0 < q i (M*t) from Nat.sub_pos_of_lt (big hi _)) hq).trans
      (Nat.sub_le _ _)
  have pe : p ≤ u i (M*t) := by
    by_contra! h
    exact (not_lt_of_ge e) (Nat.pow_lt_pow_left h (by decide))
  have cap : p ≤ (3468+1620*M)*N := by
    apply pe.trans
    have le := mem_range.mp ht
    have small := (data i hi).1
    unfold u
    rw [add_mul,mul_assoc]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M le.le))
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨cap,hp⟩,cut⟩,
    mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ht,hq⟩⟩⟩

theorem sieve (M : ℕ) : ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    1000 * ((range N).filter fun t => ∃ p : ℕ, p.Prime ∧ 2000000 < p ∧
      p^2 ∣ W (poly (M*t))).card ≤ N := by
  obtain ⟨K,hK⟩ := fewPrimes (3468+1620*M) (by omega)
  refine ⟨K,fun N hN => ?_⟩
  have num := (card_le_card (cover M N)).trans (unionBound M N _)
  have := hK N hN
  omega

end QuadSieve

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R3_H1_R1.H2 := by
  intro M _
  exact QuadSieve.sieve M

