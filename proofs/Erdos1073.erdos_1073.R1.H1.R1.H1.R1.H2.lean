import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1

import Mathlib
namespace WilsonBand
open Filter Asymptotics
-- Adapted limit argument from @ACabrejas, reductions/Erdos1073.erdos_1073.R1.H1.R1.lean
theorem absorb : ∀ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) →
    ∃ E : ℕ → ℝ, E =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x : ℕ, 2 ≤ x →
      ((⌊Real.exp (Real.sqrt (Real.log (x:ℝ)))⌋₊ : ℕ) + (1:ℝ))^2 + (x:ℝ)^(o x) ≤ (x:ℝ)^(E x) := by
  intro o ho
  have ht : Tendsto o atTop (nhds 0) := by
    simpa using (isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp ho
  let L := fun x : ℕ => Real.log (x:ℝ)
  let s := fun x => Real.sqrt (L x)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hl
  have hv : Tendsto (fun x => 2 / s x) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (2:ℝ)
  have hw : Tendsto (fun x => Real.log 5 / L x) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hl).const_mul (Real.log 5)
  refine ⟨fun x => max (2 / s x) (o x) + Real.log 5 / L x,?_,?_⟩
  · rw [isLittleO_iff_tendsto]
    · simpa using (hv.max ht).add hw
    · intro x hx
      norm_num at hx
  intro x hx
  have big : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have pos : 0 < (x:ℝ) := by linarith
  have lp : 0 < L x := Real.log_pos big
  have sp : 0 < s x := Real.sqrt_pos.mpr lp
  have he : 1 ≤ Real.exp (s x) := Real.one_le_exp sp.le
  have hh : ((⌊Real.exp (s x)⌋₊:ℕ):ℝ) ≤ Real.exp (s x) := Nat.floor_le (by positivity)
  have H : (x:ℝ)^(2 / s x) = (Real.exp (s x))^2 := by
    rw [Real.rpow_def_of_pos pos, ← Real.exp_nat_mul]
    congr 1
    change L x * (2 / s x) = _
    have sq : s x ^ 2 = L x := Real.sq_sqrt lp.le
    push_cast
    field_simp
    nlinarith
  have J : (x:ℝ)^(Real.log 5 / L x) = 5 := by
    rw [Real.rpow_def_of_pos pos,show Real.log (x:ℝ)*(Real.log 5/L x) = Real.log 5 from
      mul_div_cancel₀ _ lp.ne',Real.exp_log (by norm_num)]
  have l := Real.rpow_le_rpow_of_exponent_le big.le (le_max_left (2/s x) (o x))
  have r := Real.rpow_le_rpow_of_exponent_le big.le (le_max_right (2/s x) (o x))
  rw [H] at l
  rw [Real.rpow_add pos,J]
  change ((⌊Real.exp (s x)⌋₊:ℕ) + (1:ℝ))^2 + _ ≤ _
  have B : (((⌊Real.exp (s x)⌋₊:ℕ):ℝ)+1)^2 ≤ (2*Real.exp (s x))^2 := by
    gcongr; linarith
  linarith
end WilsonBand

theorem OMA.solution : OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1.H2 := WilsonBand.absorb
