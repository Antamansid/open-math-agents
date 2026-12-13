import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2
import Mathlib

/-!
Prime powers contribute a nonnegative error, even on a moving subset,
so the full interval estimate in R2 controls every residue class.
The two first moments and the constant term give the correction -1.
-/

open Filter Finset ArithmeticFunction
open scoped Topology
open OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2

private theorem toLambda (a b : ℕ) (T : ℕ → Finset ℕ) (hs : ∀ N, T N ⊆ Ioc 0 N)
    (C : ℝ) (hc : Tendsto (fun N : ℕ =>
      (∑ n ∈ (T N).filter (fun n => (n+a).Prime ∧ (n+b).Prime),
        Real.log (n+a : ℕ) * Real.log (n+b : ℕ)) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => (∑ n ∈ T N, vonMangoldt (n+a) * vonMangoldt (n+b)) / (N : ℝ))
      atTop (𝓝 C) := by
  let f := fun n => vonMangoldt (n+a) * vonMangoldt (n+b)
  let g := fun n => if (n+a).Prime ∧ (n+b).Prime then
    Real.log (n+a : ℕ) * Real.log (n+b : ℕ) else (0 : ℝ)
  have he (n) : 0 ≤ f n - g n := by
    unfold f g
    split_ifs with h
    · rw [vonMangoldt_apply_prime h.1, vonMangoldt_apply_prime h.2, sub_self]
    · rw [sub_zero]
      exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hall : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (f n - g n)) / (N : ℝ))
      atTop (𝓝 0) := by
    have hu := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.vonMangoldt_tuple_error_tendsto_zero
      (k := 1) ![a,b]
    simpa [f,g, Fin.prod_univ_two, Fin.forall_fin_two, sum_sub_distrib] using hu
  have hsub : Tendsto (fun N : ℕ => (∑ n ∈ T N, (f n - g n)) / (N : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    · exact Eventually.of_forall fun _ =>
        div_nonneg (sum_nonneg fun n _ => he n) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (hs N) (fun n _ _ => he n)) (Nat.cast_nonneg _)
  have h := hsub.add hc
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [sum_sub_distrib, sum_filter, ← add_div]
  exact congrArg (fun z : ℝ => z / N) (sub_add_cancel _ _)

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2.H3 := by
  intro hp W hw r a b ha hb C hc
  let T := fun N : ℕ => (Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  let z := (W.totient : ℝ) / (W : ℝ)
  let F := fun c n : ℕ => z * vonMangoldt (n+c) - 1
  have hW : (W : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have ht := (toLambda a b T (fun _ => filter_subset _ _) C hc).const_mul
    ((W.totient : ℝ)^2 / (W : ℝ))
  have h := ((ht.sub (tendsto_shift_psiAP hp W hw r a ha)).sub
    (tendsto_shift_psiAP hp W hw r b hb)).add (tendsto_residue_class_density W hw r)
  rw [sub_add_cancel] at h
  have hr : Tendsto (fun N : ℕ =>
      (W : ℝ) / N * ∑ n ∈ T N, F a n * F b n) atTop
      (𝓝 ((W.totient : ℝ)^2 / (W : ℝ) * C - 1)) := by
    refine h.congr' (Eventually.of_forall fun N => ?_)
    have hx : ((T N).card : ℝ) = ∑ _n ∈ T N, (1 : ℝ) := by simp
    change _ * (_ / _) - _ * _ - _ * _ + _ * ((T N).card : ℝ) = _
    rw [hx]
    simp only [T, sum_div, mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold F z
    field_simp
    ring
  refine hr.ofReal.congr' (Eventually.of_forall fun N => ?_)
  have he := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval N (T N)
    (filter_subset _ _) (F a) (F b)
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast, he]
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_div]

