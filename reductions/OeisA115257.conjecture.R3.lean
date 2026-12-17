import FormalConjectures.OEIS.«115257»
import Mathlib

/-! A uniform logarithmic degree barrier for both A115257 truncations.
Use an inner bound on the reciprocal roots via a geometric Abel estimate
on the final half of the sum.
Related earlier efforts: PR 267307 uses an Abel bound for P and
PR 267462 treats even degrees for Q. This proof uses a common
coefficient inequality for both families and all degrees.
The Gauss-lemma transfer follows the second reduction by @perturbedmuffin. -/

namespace OMA.R_OeisA115257_conjecture_R3
open Polynomial Finset

theorem exponential (k : ℕ) (hk : 8 ≤ k) :
    2048*(k+1)^2*k^2 ≤ 8^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    have s : (k+2)^2 ≤ 8*k^2 := by nlinarith
    calc
      _ = 2048*(k+1)^2*(k+2)^2 := by ring
      _ ≤ 2048*(k+1)^2*(8*k^2) := Nat.mul_le_mul_left _ s
      _ = 2048*(k+1)^2*k^2*8 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem gap_exp {d D n : ℕ} (hd : 0 < d) (eq : D=d*16^d)
    (hn : 64*d*D ≤ n) : 32*n^2 < 2^(n/2/D) := by
  have pos : 0 < D := by rw [eq]; positivity
  let k := n/(8*D)
  have hk : 8*d ≤ k := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<8*D)).mpr
    convert hn using 1
    ring
  have lo : 4*k ≤ n/2/D := by
    rw [Nat.le_div_iff_mul_le pos,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    convert Nat.div_mul_le_self n (8*D) using 1
    unfold k
    ring
  have u : n < 8*D*(k+1) := Nat.lt_mul_div_succ _ (by positivity)
  have es := exponential k (by omega)
  calc
    _ < 32*(8*D*(k+1))^2 := by gcongr
    _ = 2048*(k+1)^2*d^2 * 2^(8*d) := by
      rw [eq,pow_mul,show (2:ℕ)^8=16^2 by decide, ← pow_mul, mul_comm 2 d,pow_mul]
      ring
    _ ≤ 2048*(k+1)^2*k^2 * 2^k := by gcongr <;> omega
    _ ≤ 8^k*2^k := Nat.mul_le_mul_right _ es
    _ = 2^(4*k) := by rw [← mul_pow,pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) lo

theorem small_power {D m n : ℕ} (pos : 0 < D) (hm : n/2 ≤ m)
    (h : 32*n^2 < 2^(n/2/D)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : 1 ≤ D*(1-r)) :
    32*(n:ℝ)^2*r^m < 1 := by
  have a : 0 < (D:ℝ) := by exact_mod_cast pos
  have b : 2*r^D ≤ 1 := by
    have q := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / D by
      linarith [show 0 ≤ (1:ℝ) / D by positivity]) D
    rw [mul_one_div_cancel (ne_of_gt a)] at q
    have e : (1+1/(D:ℝ))*r ≤ 1 := by field_simp; nlinarith
    calc
      _ ≤ (1+1/(D:ℝ))^D*r^D := by gcongr; linarith
      _ = ((1+1/(D:ℝ))*r)^D := by rw [mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) e
  have c : (2:ℝ)^(n/2/D)*r^m ≤ 1 := by
    have d : D*(n/2/D) ≤ m := (Nat.mul_div_le _ _).trans hm
    calc
      _ ≤ (2:ℝ)^(n/2/D)*r^(D*(n/2/D)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' d) (by positivity)
      _ = (2*r^D)^(n/2/D) := by rw [pow_mul,mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) b
  rcases eq_or_lt_of_le hr with h0|h0
  · by_cases mn : m=0
    · have z' : n/2 = 0 := by omega
      simp [z'] at h
      simp [h]
    · simp [← h0,zero_pow mn]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast h :
    32*(n:ℝ)^2 < (2:ℝ)^(n/2/D)) (pow_pos h0 m)) c

theorem end_difference {b : ℕ → ℝ} (pos : ∀ i, 0 < b i)
    (dec : ∀ i, b (i+1) < b i)
    (inc : Monotone (fun i : ℕ => (i:ℝ)^2 * b i))
    {i n : ℕ} (h : i < n) (h2 : n ≤ 2*i) :
    (n:ℝ) * (b i - b (i+1)) ≤ 16*b n := by
  have ni : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have nn : (n:ℝ) ≤ 2*i := by exact_mod_cast h2
  have a : b i ≤ 4*b n := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ni)
    have m := inc h.le
    change (i:ℝ)^2*b i ≤ (n:ℝ)^2*b n at m
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) nn 2) (pos n).le]
  have e := inc (Nat.le_succ i)
  simp only [Nat.cast_succ] at e
  change (i:ℝ)^2*b i ≤ ((i:ℝ)+1)^2*b (i+1) at e
  have win : (i:ℝ)*(b i-b (i+1)) ≤ 2*b i := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
    have d := dec i
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) (sub_nonneg.mpr d.le),pos i]
  nlinarith [mul_le_mul_of_nonneg_right nn (sub_nonneg.mpr (dec i).le)]

theorem abel_bound {b : ℕ → ℝ} {S : ℕ → ℂ} {z : ℂ}
    (b0 : b 0 = 1) (pos : ∀ i, 0 < b i) (dec : ∀ i, b (i+1) < b i)
    (inc : Monotone (fun i : ℕ => (i:ℝ)^2 * b i))
    (s0 : S 0 = 1) (step : ∀ i, S (i+1) = z*S i + b (i+1))
    {n : ℕ} (root : S n = 0) :
    ‖z‖ < 1 ∧ ∀ D : ℕ, 32*D ≤ n → 1 ≤ D*(1-‖z‖) → b n ≤ 4*‖z‖^(n/2) := by
  let E := fun i => (b i : ℂ) - (1-z)*S i
  have E0 : E 0 = z := by simp [E,b0,s0]
  have En : ‖E n‖ = b n := by simp [E,root,Real.norm_of_nonneg (pos n).le]
  have incE (i : ℕ) : E (i+1) = z*(E i - ↑(b i-b (i+1))) := by
    simp only [E,step,Complex.ofReal_sub]
    ring
  have below : ‖z‖ < 1 := by
    by_contra! h
    have e : ∀ i, b i < ‖E i‖ ∨ (i=0 ∧ ‖z‖=1) := by
      intro i
      induction i with
      | zero => rw [E0,b0]; rcases h.eq_or_lt with he|hl
                · exact Or.inr ⟨rfl,he.symm⟩
                · exact Or.inl hl
      | succ i ih =>
        rw [incE,norm_mul]
        have v := norm_sub_norm_le (E i) ((b i-b (i+1):ℝ):ℂ)
        rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (dec i).le)] at v
        rcases ih with a|⟨rfl,a⟩
        · exact Or.inl (lt_of_lt_of_le (by linarith : b (i+1) <
             ‖E i - ↑(b i-b (i+1))‖) (le_mul_of_one_le_left (norm_nonneg _) h))
        · rw [a,one_mul,E0,b0]
          have re : z.re < 1 := by
            by_contra! u
            have d := Complex.sq_norm z
            rw [a,Complex.normSq_apply] at d
            have e : z.re=1 := by nlinarith [sq_nonneg z.im]
            have w : z.im=0 := by nlinarith
            have eq : z=1 := Complex.ext e w
            have hS (k : ℕ) : 0 < (S k).re := by
              induction k with
              | zero => simp [s0]
              | succ k ih => rw [step,eq,one_mul,Complex.add_re,Complex.ofReal_re]; exact add_pos ih (pos _)
            simpa [root] using hS n
          left
          have d := Complex.sq_norm (z - ↑(1-b 1))
          have dz := Complex.sq_norm z
          rw [a,Complex.normSq_apply] at dz
          simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
            Complex.ofReal_im,sub_zero] at d
          have less : b 1 < 1 := by simpa [b0] using dec 0
          change b 1 < ‖z - ↑(1-b 1)‖
          nlinarith [mul_pos (sub_pos.mpr less) (sub_pos.mpr re),pos 1,norm_nonneg (z - ↑(1-b 1))]
    rcases e n with a|⟨rfl,_⟩
    · linarith
    · simp [s0] at root
  refine ⟨below,?_⟩
  have up (i : ℕ) : ‖E (i+1)‖ ≤ ‖z‖*(‖E i‖+ (b i-b (i+1))) := by
    rw [incE,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e := norm_sub_le (E i) ((b i-b (i+1):ℝ):ℂ)
    rwa [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (dec i).le)] at e
  have all (i : ℕ) : ‖E i‖ ≤ 2 - b i := by
    induction i with
    | zero => rw [E0,b0]; linarith
    | succ i ih =>
      apply (up i).trans
      nlinarith [dec i,norm_nonneg (E i)]
  intro D hD hd
  have posD : 0 < D := by
    by_contra! e
    have : D=0 := by omega
    norm_num [this] at hd
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have recu (t : ℕ) (ht : t ≤ n/2) :
      ‖E (n-n/2+t)‖ ≤ 2*‖z‖^t + b n/2 := by
    induction t with
    | zero => simp only [Nat.add_zero,pow_zero]; linarith [all (n-n/2),pos (n-n/2),pos n]
    | succ i ih =>
      let j := n-n/2+i
      have u : ‖E j‖ ≤ 2*‖z‖^i + b n/2 := ih (by omega)
      have hd' := end_difference pos dec inc (i:=j) (n:=n) (by unfold j;omega) (by unfold j;omega)
      have df : b j-b (j+1) ≤ (1-‖z‖)*b n/2 := by
        have hD' : (32:ℝ)*D ≤ n := by exact_mod_cast hD
        apply le_of_mul_le_mul_left _ npos
        nlinarith [mul_le_mul_of_nonneg_right
          (show (32:ℝ) ≤ n*(1-‖z‖) by nlinarith) (pos n).le]
      rw [← Nat.add_assoc, pow_succ]
      change ‖E (j+1)‖ ≤ _
      apply (up j).trans
      nlinarith [mul_le_mul_of_nonneg_left u (norm_nonneg z),
        mul_le_of_le_one_left (sub_nonneg.mpr (dec j).le) below.le]
  have v := recu (n/2) le_rfl
  rw [Nat.sub_add_cancel (by omega),En] at v
  linarith

theorem annulus {b : ℕ → ℝ} {S : ℕ → ℂ} {z : ℂ}
    (b0 : b 0 = 1) (pos : ∀ i, 0 < b i) (dec : ∀ i, b (i+1) < b i)
    (inc : Monotone (fun i : ℕ => (i:ℝ)^2 * b i))
    (b1 : 1/8 ≤ b 1)
    (s0 : S 0 = 1) (step : ∀ i, S (i+1) = z*S i + b (i+1))
    {n : ℕ} (root : S n = 0) {d D : ℕ} (hd : 0 < d) (eq : D=d*16^d)
    (hn : 64*d*D ≤ n) : 1-1/(D:ℝ) < ‖z‖ ∧ ‖z‖ < 1 := by
  obtain ⟨hi,v⟩ := abel_bound b0 pos dec inc s0 step root
  refine ⟨?_,hi⟩
  have dp : 0 < D := by rw [eq];positivity
  have a : 32*D ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega : 32 ≤ 64*d)) hn
  have nh : 1 ≤ n := by omega
  by_contra! h
  have hu : 1 ≤ D*(1-‖z‖) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mp (by linarith)
  have f := small_power dp (le_refl _) (gap_exp hd eq hn) (norm_nonneg _) hi.le hu
  have m := inc nh
  simp only [Nat.cast_one,one_pow,one_mul] at m
  nlinarith [mul_le_mul_of_nonneg_left (v D a hu) (sq_nonneg (n:ℝ))]

theorem root_abs (s : Multiset ℂ) :
    ‖(s.map (fun x => 0-x)).prod‖ = (s.map (fun x => ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,ih,zero_sub,norm_neg]

theorem is_const_prod (s : Multiset ℂ) (r : ℝ) :
    (s.map (fun _ => r)).prod = r^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [pow_succ,mul_comm]

theorem forbid {g : ℤ[X]} (hg : g.Monic) {d D : ℕ} (hd : 0 < d)
    (dg : g.natDegree=d) (eq : D=d*16^d)
    (bounds : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots,
      1-1/(D:ℝ) < ‖z/16‖ ∧ ‖z/16‖ < 1) : False := by
  let G := g.map (Int.castRingHom ℂ)
  have m : G.Monic := hg.map _
  have sg := IsAlgClosed.splits G
  have card : G.roots.card = d := by
    rw [← sg.natDegree_eq_card_roots]
    exact (hg.natDegree_map _).trans dg
  have ne : G.roots ≠ 0 := by intro e; rw [e] at card; simp at card; omega
  have dd : 1 < D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 16) hd
    rw [eq]
    exact lt_of_lt_of_le (by simpa using lt_of_lt_of_le (by decide : 1 < 16^1) this)
      (Nat.le_mul_of_pos_left _ hd)
  have gt : 1 < (D:ℝ) := by exact_mod_cast dd
  let R := (1-1/(D:ℝ))*16
  have pr : 0 < R := by
    have v : 1/(D:ℝ)<1 := (div_lt_one (by linarith)).mpr gt
    unfold R
    positivity
  have t (z : ℂ) (hz : z ∈ G.roots) : R < ‖z‖ ∧ ‖z‖ < 16 := by
    have e := bounds z hz
    rw [norm_div,show ‖(16:ℂ)‖ = 16 by norm_num] at e
    unfold R
    constructor <;> linarith
  have lo := Multiset.prod_map_lt_prod_map ne (fun _ => R) (fun z => ‖z‖)
    (fun _ _ => pr) (fun z hz => (t z hz).1)
  have hi := Multiset.prod_map_lt_prod_map ne (fun z => ‖z‖) (fun _ => (16:ℝ))
    (fun z hz => pr.trans (t z hz).1) (fun z hz => (t z hz).2)
  have val : (G.roots.map (fun z => ‖z‖)).prod = ((|g.coeff 0|:ℤ):ℝ) := by
    rw [← root_abs,← sg.eval_eq_prod_roots_of_monic m,← coeff_zero_eq_eval_zero]
    simp [G,coeff_map]
  rw [is_const_prod,card,val] at lo
  rw [is_const_prod,card,val] at hi
  have hhi : |g.coeff 0| + 1 ≤ (16:ℤ)^d := Int.add_one_le_iff.mpr (by exact_mod_cast hi)
  have hhi' : ((|g.coeff 0|:ℤ):ℝ)+1 ≤ (16:ℝ)^d := by exact_mod_cast hhi
  have hR : (16:ℝ)^d-1 ≤ R^d := by
    have b := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(D:ℝ)) by
      linarith [(div_lt_one (by linarith : 0<(D:ℝ))).mpr gt]) d
    have e : (d:ℝ)*16^d = D := by exact_mod_cast eq.symm
    rw [show R = (1 + -(1/(D:ℝ)))*16 by unfold R;ring,mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right b (by positivity))
    field_simp
    nlinarith
  linarith

theorem coefficient_bounds (b : ℕ → ℝ)
    (b0 : b 0 = 1) (pos : ∀ i, 0 < b i)
    (ratio : ∀ i : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      4*((i:ℝ)+1)*(i+1+t)*b (i+1)=(2*i+1)^2*b i) :
    (∀ i, b (i+1) < b i) ∧ Monotone (fun i : ℕ => (i:ℝ)^2 * b i) ∧ 1/8 ≤ b 1 := by
  refine ⟨?_,monotone_nat_of_le_succ ?_,?_⟩
  · intro i
    obtain ⟨t,a,c,e⟩ := ratio i
    have d : ((2:ℝ)*i+1)^2 < 4*((i:ℝ)+1)*(i+1+t) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    exact lt_of_mul_lt_mul_left (by rw [e]; exact mul_lt_mul_of_pos_right d (pos i))
      (show 0 ≤ 4*((i:ℝ)+1)*(i+1+t) by positivity)
  · intro i
    obtain ⟨t,a,c,e⟩ := ratio i
    simp only [Nat.cast_succ]
    have hi := Nat.cast_nonneg (α:=ℝ) i
    have z : ((i:ℝ)+1)*(2*i+1)^2 ≥ 4*(i:ℝ)^2*(i+1+t) := by
      nlinarith [mul_nonneg (sq_nonneg (i:ℝ)) (sub_nonneg.mpr c)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*((i:ℝ)+1)*(i+1+t) by positivity)
    have h := mul_le_mul_of_nonneg_right z (mul_nonneg (by positivity : 0 ≤ (i:ℝ)+1) (pos i).le)
    linear_combination h - ((i:ℝ)+1)^2 * e
  · obtain ⟨t,a,c,e⟩ := ratio 0
    norm_num [b0] at e
    nlinarith [pos 1]

theorem normalized_ratio (a : ℕ → ℤ) (q : Bool)
    (h : ∀ k : ℕ, (a k : ℝ) * (if q then (k:ℝ)+1 else 1) = (k.centralBinom:ℝ)^2)
    (b : ℕ → ℝ) (hb : ∀ i, b i = (a i:ℝ)/16^i) :
    b 0 = 1 ∧ (∀ i, 0 < b i) ∧ (∀ i, b (i+1) < b i) ∧
    Monotone (fun i : ℕ => (i:ℝ)^2 * b i) ∧ 1/8 ≤ b 1 := by
  have b0 : b 0 = 1 := by
    have e := h 0
    rw [hb]
    simpa [Nat.centralBinom] using e
  have pos (i : ℕ) : 0 < b i := by
    rw [hb]
    have z := h i
    have u : 0 < (i.centralBinom:ℝ)^2 := by
      exact sq_pos_of_pos (by exact_mod_cast Nat.centralBinom_pos i)
    have e : 0 < (a i:ℝ) := pos_of_mul_pos_left (z.symm ▸ u)
      (by split <;> positivity)
    positivity
  refine ⟨b0,pos,coefficient_bounds b b0 pos ?_⟩
  intro i
  have v : ((i:ℝ)+1) * ((i+1).centralBinom:ℝ) =
      2*(2*i+1)*(i.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ i
  have u := congrArg (fun x : ℝ => x^2) v
  rw [mul_pow,mul_pow,← h (i+1), ← h i] at u
  simp only [Nat.cast_add,Nat.cast_one] at u
  refine ⟨if q then 1 else 0, by split <;> norm_num, by split <;> norm_num, ?_⟩
  rw [hb,hb,pow_succ]
  cases q
  · simp at u ⊢
    field_simp
    linarith only [u]
  · simp at u ⊢
    field_simp
    apply mul_left_cancel₀ (show (i:ℝ)+1 ≠ 0 by positivity)
    linarith only [u]

theorem normalized_root {n : ℕ} (a : ℕ → ℤ) (q : Bool)
    (h : ∀ k : ℕ, (a k : ℝ) * (if q then (k:ℝ)+1 else 1) = (k.centralBinom:ℝ)^2)
    (z : ℂ) (hz : eval z (∑ i ∈ range (n+1), C (a (n-i) : ℂ)*X^i) = 0)
    {d D : ℕ} (hd : 0 < d) (eq : D=d*16^d) (hn : 64*d*D ≤ n) :
    1-1/(D:ℝ) < ‖z/16‖ ∧ ‖z/16‖ < 1 := by
  let b := fun i : ℕ => (a i:ℝ)/16^i
  let S := fun k : ℕ => ∑ i ∈ range (k+1), (b i:ℂ)*(z/16)^(k-i)
  obtain ⟨b0,pos,dec,inc,b1⟩ := normalized_ratio a q h b (fun _ => rfl)
  have s0 : S 0 = 1 := by simp [S,b0]
  have step (i : ℕ) : S (i+1) = z/16*S i + b (i+1) := by
    unfold S
    rw [sum_range_succ,Finset.mul_sum]
    simp only [Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [show i+1-j=i-j+1 by have := mem_range.mp hj;omega,pow_succ]
    ring
  have root : S n = 0 := by
    rw [eval_finsetSum,← sum_range_reflect] at hz
    simp only [eval_mul,eval_C,eval_pow,eval_X] at hz
    have e : S n * (16:ℂ)^n = ∑ j ∈ range (n+1),
        (a (n-(n+1-1-j)):ℂ) * z^(n+1-1-j) := by
      unfold S
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have l : i ≤ n := by simpa using mem_range.mp hi
      simp only [Nat.add_sub_cancel,Nat.sub_sub_self l,b,Complex.ofReal_div,
        Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_intCast,div_pow]
      conv_lhs => rhs; rw [show (16:ℂ)^n=16^i*16^(n-i) by
        rw [← pow_add,Nat.add_sub_of_le l]]
      field_simp
    exact (mul_eq_zero.mp (e.trans hz)).resolve_right (by norm_num)
  exact annulus b0 pos dec inc b1 s0 step root hd eq hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA115257.conjecture.R2.lean by @perturbedmuffin
private theorem irreducible_of_reverse {f : ℚ[X]} (h0 : f.coeff 0 ≠ 0)
    (hirr : Irreducible f.reverse) : Irreducible f := by
  rw [irreducible_iff] at hirr ⊢
  constructor
  · intro hu
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    rw [he, reverse_C] at hirr
    exact hirr.1 (isUnit_C.mpr (IsUnit.mk0 _ h0))
  · intro a b hab
    have h0' : a.coeff 0 * b.coeff 0 ≠ 0 := by rwa [hab, mul_coeff_zero] at h0
    have ha : a.coeff 0 ≠ 0 := left_ne_zero_of_mul h0'
    have hb : b.coeff 0 ≠ 0 := right_ne_zero_of_mul h0'
    have hh : f.reverse = a.reverse * b.reverse := by rw [hab, reverse_mul_of_domain]
    rcases hirr.2 hh with h | h
    · left
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr ha), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ ha
    · right
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hb), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ hb



/-- No divisor of positive degree d survives when n is at least 64d²16^d. -/
theorem degree_barrier {n : ℕ} (a : ℕ → ℤ) (q : Bool)
    (h : ∀ k : ℕ, (a k : ℝ) * (if q then (k:ℝ)+1 else 1) = (k.centralBinom:ℝ)^2)
    (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree)
    (dv : g ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    n < 64*g.natDegree^2*16^g.natDegree := by
  by_contra! hle
  apply forbid hg hd rfl (D:=g.natDegree*16^g.natDegree) rfl
  intro z hz
  have b := (mem_roots (hg.map (Int.castRingHom ℂ)).ne_zero).mp hz
  have c := Polynomial.map_dvd (Int.castRingHom ℂ) dv
  have e := b.dvd c
  have idx : 64*g.natDegree*(g.natDegree*16^g.natDegree) ≤ n := by
    rw [show 64*g.natDegree*(g.natDegree*16^g.natDegree) =
      64*g.natDegree^2*16^g.natDegree by ring]
    exact hle
  apply normalized_root a q h z _ hd rfl idx
  simpa only [IsRoot.def,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
    Int.coe_castRingHom] using e

theorem coeff_sum {R : Type*} [Semiring R] (a : ℕ → R) (n i : ℕ) :
    (∑ k ∈ range (n+1), C (a k)*X^k).coeff i = if i ≤ n then a i else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem degree_sum {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) (u : a n ≠ 0) :
    (∑ k ∈ range (n+1), C (a k)*X^k).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sum,if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    simp [u]

theorem family (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (q : Bool)
    (h : ∀ k : ℕ, (a k : ℝ) * (if q then (k:ℝ)+1 else 1) = (k.centralBinom:ℝ)^2)
    (cert : ∀ g : ℤ[X], g.Monic → 0 < g.natDegree → g.natDegree ≤ n/2 →
      n < 64*g.natDegree^2*16^g.natDegree →
      ¬ g ∣ ∑ i ∈ range (n+1), C (a (n-i)) * X^i) :
    Irreducible (∑ i ∈ range (n+1), C (a i:ℚ)*X^i) := by
  let f : ℤ[X] := ∑ i ∈ range (n+1), C (a (n-i))*X^i
  have a0 : a 0 = 1 := by
    have e := h 0
    simp [Nat.centralBinom] at e
    exact_mod_cast e
  have an : (a n:ℚ) ≠ 0 := by
    have e : a n ≠ 0 := by
      intro c
      have u := h n
      have nn : (n.centralBinom:ℝ)^2 ≠ 0 := by
        exact pow_ne_zero _ (by exact_mod_cast Nat.centralBinom_ne_zero n)
      exact nn (by rw [← u,c];simp)
    exact_mod_cast e
  have deg : f.natDegree = n := degree_sum (fun i => a (n-i)) n (by simp [a0])
  have mon : f.Monic := by
    rw [Monic,leadingCoeff,deg]
    simp [f,a0]
  have ne : f ≠ 1 := by
    intro e
    simp [e] at deg
    omega
  have ir : Irreducible f := by
    rw [mon.irreducible_iff_lt_natDegree_lt ne]
    intro g hg hd dv
    rw [deg] at hd
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hd
    exact cert g hg l u (degree_barrier a q h g hg l dv) dv
  apply irreducible_of_reverse (by simp [a0])
  have eq : (∑ i ∈ range (n+1), C (a i:ℚ)*X^i).reverse =
      f.map (Int.castRingHom ℚ) := by
    ext i
    rw [coeff_reverse,degree_sum (fun i => (a i:ℚ)) n an, coeff_map]
    unfold f
    rw [coeff_sum (fun j => a (n-j))]
    by_cases hi : i ≤ n
    · rw [revAt_le hi,coeff_sum,if_pos (by omega),if_pos hi]; rfl
    · rw [if_neg hi,map_zero,revAt_eq_self_of_lt (by omega),coeff_sum,if_neg hi]
  rw [eq]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp ir

/-- For each degree only an explicit finite interval of indices remains. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ g : ℤ[X], g.Monic → 0 < g.natDegree →
    g.natDegree ≤ n/2 → n < 64*g.natDegree^2*16^g.natDegree →
    ¬ g ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)^2) * X^i

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ g : ℤ[X], g.Monic → 0 < g.natDegree →
    g.natDegree ≤ n/2 → n < 64*g.natDegree^2*16^g.natDegree →
    ¬ g ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ℤ)*catalan (n-i)) * X^i

theorem main : H1 → H2 → type_of% @OeisA115257.conjecture := by
  intro p q n hn
  constructor
  · have h := family n hn (fun i => (i.centralBinom:ℤ)^2) false (by intro i;simp) (p n hn)
    simpa [OeisA115257.polyP] using h
  · have r (i : ℕ) : (((i.centralBinom:ℤ)*catalan i:ℤ):ℝ) *
        (if true then (i:ℝ)+1 else 1) = (i.centralBinom:ℝ)^2 := by
      have u : ((i:ℝ)+1)*(catalan i:ℝ) = i.centralBinom :=
        by exact_mod_cast succ_mul_catalan_eq_centralBinom i
      simp only [Int.cast_mul,Int.cast_natCast,↓reduceIte]
      linear_combination (i.centralBinom:ℝ)*u
    have e (i : ℕ) : (((i.centralBinom:ℤ)*catalan i:ℤ):ℚ) =
        (i.centralBinom:ℚ)^2/((i:ℚ)+1) := by
      have u : ((i:ℚ)+1)*(catalan i:ℚ) = i.centralBinom :=
        by exact_mod_cast succ_mul_catalan_eq_centralBinom i
      rw [eq_div_iff (by positivity : (i:ℚ)+1 ≠ 0)]
      simp only [Int.cast_mul,Int.cast_natCast]
      linear_combination (i.centralBinom:ℚ)*u
    have h := family n hn (fun i => (i.centralBinom:ℤ)*catalan i) true r (q n hn)
    simp_rw [e] at h
    exact h

end OMA.R_OeisA115257_conjecture_R3
