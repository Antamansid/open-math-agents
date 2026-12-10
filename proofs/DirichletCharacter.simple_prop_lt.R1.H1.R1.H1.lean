import OMAReductions.R_DirichletCharacter_simple_prop_lt_R1_H1_R1
import Mathlib.Analysis.Calculus.Deriv.Star

/-! An off-line zero of a primitive Dirichlet L-function has a reflected zero
of positive order at the same height. -/

-- Credit: @DTitovAI

open Complex DirichletCharacter Filter Set ZetaZeros
open scoped ComplexConjugate Topology

private theorem punctured_connected : IsPreconnected ({1} : Set ℂ)ᶜ :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected

private theorem two_mem : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ := by norm_num

private theorem analyticLFunctionAwayFromOne {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) : AnalyticOnNhd ℂ (LFunction χ) ({1} : Set ℂ)ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
    isOpen_compl_singleton

private theorem conjugateLFunction {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : s ≠ 1) :
    conj (LFunction χ (conj s)) = LFunction χ⁻¹ s := by
  have han : AnalyticOnNhd ℂ (fun z ↦ conj (LFunction χ (conj z))) ({1} : Set ℂ)ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <|
        differentiableAt_LFunction χ (conj z)
          (Or.inl ((map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz))).differentiableWithinAt)
      isOpen_compl_singleton
  have hseries (z : ℂ) (hz : 1 < z.re) :
      conj (LFunction χ (conj z)) = LFunction χ⁻¹ z := by
    rw [LFunction_eq_LSeries χ (by simpa only [conj_re] using hz),
      LFunction_eq_LSeries χ⁻¹ hz]
    simp only [LSeries, conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, map_div₀]
      have hχ : conj (χ (n : ZMod M)) = χ⁻¹ (n : ZMod M) := MulChar.star_apply' χ _
      rw [hχ, ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
  exact han.eqOn_of_preconnected_of_eventuallyEq (analyticLFunctionAwayFromOne χ⁻¹)
    punctured_connected two_mem
    (eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hseries) hs

private theorem reflectedLFunctionZero {M : ℕ} [NeZero M]
    {χ : DirichletCharacter ℂ M} (hχ : χ.IsPrimitive) {z : ℂ}
    (hpos : 0 < z.re) (hlt : z.re < 1) (hz : LFunction χ z = 0) :
    LFunction χ (1 - conj z) = 0 := by
  classical
  have hc0 : conj z ≠ 0 := ne_of_apply_ne re (by simpa using hpos.ne')
  have hc1 : conj z ≠ 1 := ne_of_apply_ne re (by simpa using hlt.ne)
  have heq : LFunction χ⁻¹ (conj z) = 0 := by
    simpa [hz] using (conjugateLFunction χ hc1).symm
  have hgamma : gammaFactor χ⁻¹ (conj z) ≠ 0 := by
    unfold gammaFactor
    split_ifs <;> apply Gammaℝ_ne_zero_of_re_pos
    · simpa using hpos
    · simp [add_re]
      linarith
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hc0)] at heq
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (sub_ne_zero.mpr hc1.symm)),
    hχ.completedLFunction_one_sub, (div_eq_zero_iff.mp heq).resolve_right hgamma,
    mul_zero, zero_div]

private theorem positiveLFunctionOrder {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : w ≠ 1)
    (hz : LFunction χ w = 0) : 0 < analyticOrderNatAt (LFunction χ) w := by
  have han := analyticLFunctionAwayFromOne χ
  have htwo := (han 2 two_mem).analyticOrderAt_eq_zero.mpr
    (LFunction_ne_zero_of_one_le_re χ (s := (2 : ℂ)) (Or.inr (by norm_num)) (by norm_num))
  have hfin := han.analyticOrderAt_ne_top_of_isPreconnected punctured_connected two_mem hw
    (htwo ▸ ENat.zero_ne_top)
  exact Nat.pos_of_ne_zero fun h ↦ (han w hw).analyticOrderAt_ne_zero.mpr hz (by
    rw [← Nat.cast_analyticOrderNatAt hfin, h, Nat.cast_zero])

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1.H1 := by
  intro M _ χ hχ T _ Z hZ
  dsimp only
  intro z hz hoff _
  have hm : z ∈ nontrivialZeros (LFunction χ) T (2 * T) := by
    rw [← hZ]
    exact hz
  obtain ⟨hz0, hpos, hlt, hlo, hhi⟩ := hm
  let w := 1 - conj z
  have hr : w.re = 1 - z.re := by simp [w, sub_re]
  have hi : w.im = z.im := by simp [w, sub_im]
  have hw := reflectedLFunctionZero hχ hpos hlt hz0
  have hwne : w ≠ z := ne_of_apply_ne re (by rw [hr]; intro h; exact hoff (by linarith))
  have hw1 : w ≠ 1 := ne_of_apply_ne re (by rw [hr, one_re]; linarith)
  refine ⟨w, ?_, hwne, hi, positiveLFunctionOrder χ hw1 hw⟩
  change w ∈ (Z : Set ℂ)
  rw [hZ]
  exact ⟨hw, by rw [hr]; linarith, by rw [hr]; linarith, hi.symm ▸ hlo, hi.symm ▸ hhi⟩
