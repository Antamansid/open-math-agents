import OMAReductions.R_oeis_a332887_R1_H2_R1
import Mathlib

/-!
An elementary partition upper bound from a truncated Euler product.
No partition asymptotic or modular form input is used.
-/
namespace PartitionWindow
open Finset Real

noncomputable def p (n : ℕ) := Fintype.card (Nat.Partition n)

theorem pos (n : ℕ) : 0 < p n := Fintype.card_pos

theorem mono : Monotone p := by
  apply monotone_nat_of_le_succ
  intro n
  let f : Nat.Partition n → Nat.Partition (n+1) := fun P =>
    ⟨1 ::ₘ P.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|h
      · decide
      · exact P.parts_pos h, by simp [P.parts_sum,add_comm]⟩
  apply Fintype.card_le_of_injective f
  intro P Q h
  have he := congrArg (fun R : Nat.Partition (n+1) => R.parts.erase 1) h
  apply Nat.Partition.ext
  simpa [f] using he

theorem count_sum {n : ℕ} (P : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, Multiset.count i P.parts * i = n := by
  have hs : P.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have hm := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨P.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
  calc
    _ = ∑ i ∈ P.parts.toFinset, Multiset.count i P.parts * i := by
      symm
      apply sum_subset hs
      intro i _ hi
      simp only [Multiset.mem_toFinset] at hi
      rw [Multiset.count_eq_zero.mpr hi,zero_mul]
    _ = _ := by simpa [smul_eq_mul] using (sum_multiset_count P.parts).symm.trans P.parts_sum

lemma weight_bound (n : ℕ) {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    (p n : ℝ) * x^n ≤ ∏ i ∈ Icc 1 n, (1-x^i)⁻¹ := by
  classical
  let I := Icc 1 n
  let J := fun _ : ℕ => range (n+1)
  let code := fun P : Nat.Partition n => fun i (_ : i ∈ I) => Multiset.count i P.parts
  have hinj : Function.Injective code := by
    intro P Q h
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro i
    by_cases hi : i ∈ I
    · exact congrFun (congrFun h i) hi
    · have h0 (R : Nat.Partition n) : i ∉ R.parts :=
        fun he => hi (mem_Icc.mpr ⟨R.parts_pos he,Nat.Partition.le_of_mem_parts he⟩)
      simp [Multiset.count_eq_zero.mpr (h0 P), Multiset.count_eq_zero.mpr (h0 Q)]
  have hs : univ.image code ⊆ I.pi J := by
    intro u hu
    obtain ⟨P,_,rfl⟩ := mem_image.mp hu
    apply mem_pi.mpr
    intro i hi
    have hh := single_le_sum (f := fun m => Multiset.count m P.parts * m)
      (fun _ _ => Nat.zero_le _) hi
    rw [count_sum] at hh
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (mem_Icc.mp hi).1).trans hh))
  let wt := fun f : (i : ℕ) → i ∈ I → ℕ => ∏ i ∈ I.attach, (x^i.val)^(f i.val i.property)
  have he (P : Nat.Partition n) : wt (code P) = x^n := by
    unfold wt code
    simp_rw [← pow_mul, mul_comm _ (Multiset.count _ P.parts)]
    rw [prod_pow_eq_pow_sum, sum_attach I (fun i => Multiset.count i P.parts * i), count_sum]
  calc
    _ = ∑ P : Nat.Partition n, wt (code P) := by simp [he,p]
    _ = ∑ f ∈ univ.image code, wt f := (sum_image hinj.injOn).symm
    _ ≤ ∑ f ∈ I.pi J, wt f :=
      sum_le_sum_of_subset_of_nonneg hs (fun f _ _ => prod_nonneg fun _ _ => by positivity)
    _ = ∏ i ∈ I, ∑ j ∈ J i, (x^i)^j :=
      (prod_sum I J (fun i j => (x^i)^j)).symm
    _ ≤ _ := by
      refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => by positivity) ?_
      intro i hi
      have hh := hasSum_geometric_of_lt_one (pow_nonneg hx.le i)
        (pow_lt_one₀ hx.le h1 (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega))
      exact (hh.summable.sum_le_tsum _ (fun j _ => by positivity)).trans_eq hh.tsum_eq

lemma geo_tail (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ i ∈ Icc 1 n, (exp (-y))^i ≤ 1/y := by
  let z := exp (-y)
  have hz : 0 < z := exp_pos _
  have hz1 : z < 1 := exp_lt_one_iff.mpr (by linarith)
  have hh := hasSum_geometric_of_lt_one hz.le hz1
  have h0 : 0 ∉ Icc 1 n := by simp
  have h := (hh.summable.sum_le_tsum (insert 0 (Icc 1 n))
    (fun j _ => by positivity)).trans_eq hh.tsum_eq
  rw [sum_insert h0,pow_zero] at h
  have h1 : (1+y) * z ≤ 1 := by
    unfold z
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos y),one_mul,add_comm]
    exact add_one_le_exp y
  have h2 : (1-z)⁻¹ ≤ 1 + 1/y := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-z)]
    field_simp
    nlinarith
  change ∑ i ∈ Icc 1 n, z^i ≤ 1/y
  linarith

theorem finite_euler (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ i ∈ Icc 1 n, -log (1 - exp (-y)^i) ≤ (π^2 / 6) / y := by
  have hz : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  have H (i : ℕ) (hi : i ∈ Icc 1 n) :
      HasSum (fun j : ℕ => (exp (-y)^i)^(j+1) / ((j:ℝ)+1)) (-log (1-exp (-y)^i)) :=
    hasSum_pow_div_log_of_abs_lt_one (by
      rw [abs_of_pos (by positivity)]
      exact pow_lt_one₀ (exp_pos _).le hz (by have := (mem_Icc.mp hi).1; omega))
  have hzeta : HasSum (fun j : ℕ => (1:ℝ) / ((j:ℝ)+1)^2) (π^2/6) := by
    have hu := (hasSum_nat_add_iff 1 (f := fun j : ℕ => (1:ℝ) / (j:ℝ)^2)
      (g := π^2/6)).mpr (by simpa using hasSum_zeta_two)
    simpa using hu
  apply hasSum_le _ (hasSum_sum H) (hzeta.div_const y)
  intro j
  rw [← sum_div]
  have hpos : (0:ℝ) < (j:ℝ)+1 := by positivity
  have he (i : ℕ) : (exp (-y)^i)^(j+1) = exp (-(((j:ℝ)+1)*y))^i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← exp_nat_mul]
    push_cast
    rw [mul_neg]
  simp_rw [he]
  refine (div_le_div_of_nonneg_right (geo_tail n (mul_pos hpos hy)) hpos.le).trans_eq ?_
  field_simp

theorem log_bound (X : ℕ) {y : ℝ} (hy : 0 < y) : log (p X) ≤ X*y + (π^2/6)/y := by
  have h1 : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp : (0:ℝ) < p X := by exact_mod_cast pos X
  have h := Real.log_le_log (by positivity) (weight_bound X (exp_pos _) h1)
  have hz (i) (hi : i ∈ Icc 1 X) : 0 < 1-exp (-y)^i :=
    sub_pos.mpr (pow_lt_one₀ (exp_pos _).le h1 (by have := (mem_Icc.mp hi).1; omega))
  rw [log_mul hp.ne' (by positivity), log_pow, log_exp,
    log_prod (fun i hi => (inv_pos.mpr (hz i hi)).ne')] at h
  simp_rw [log_inv] at h
  have he := h.trans (finite_euler X hy)
  linarith

theorem optimized (X : ℕ) (hx : 0 < X) : log (p X) ≤ (2*π / √6) * √X := by
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  let a := π / √6
  have ha : 0 < a := by unfold a; positivity
  have hs : a^2 = π^2/6 := by unfold a; rw [div_pow, Real.sq_sqrt (by norm_num)]
  apply (log_bound X (show 0 < a / √X by positivity)).trans_eq
  have he : (X:ℝ)*(a/√X) = a*√X := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),mul_assoc,mul_self_sqrt hX.le,mul_comm]
  rw [he,← hs,show a^2 / (a/√X) = a*√X by field_simp]
  unfold a
  ring

theorem coeff : 2*π / √6 ≤ (371:ℝ)/100 * log 2 := by
  have h6 : (2449:ℝ)/1000 < √6 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg (6:ℝ)]
  rw [div_le_iff₀ (by positivity : 0 < √(6:ℝ))]
  nlinarith [Real.pi_lt_d4, Real.log_two_gt_d9,
    mul_pos (sub_pos.mpr h6) (sub_pos.mpr Real.log_two_gt_d9)]

theorem growth (X : ℕ) (hx : 0 < X) : log (p X) ≤ 371/100 * log 2 * √X :=
  (optimized X hx).trans (mul_le_mul_of_nonneg_right
    coeff (Real.sqrt_nonneg _))

end PartitionWindow

theorem OMA.solution : OMA.R_oeis_a332887_R1_H2_R1.H1 := ⟨PartitionWindow.mono,PartitionWindow.pos,PartitionWindow.growth⟩
