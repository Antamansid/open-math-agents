import FormalConjectures.Millennium.NavierStokes

/-!
Parabolic scaling reduces the whole-space problem to a small kinetic energy
ball at viscosity one. The norm is supercritical. The small-data statement
below would already imply the full unforced claim, with no assertion that
such an energy threshold is known.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R3

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- Normalize viscosity and shrink energy by a spatial dilation r.
Transport the full smooth solution back by the inverse parabolic map. -/
def H1 : Prop :=
  ∀ (ν : ℝ), 0 < ν → ∀ u : ℝ³ → ℝ³, InitialVelocityConditionDecay u →
    ∀ r : ℝ, 1 ≤ r →
    let g : ℝ³ → ℝ³ := fun x => (r/ν) • u (r • x)
    InitialVelocityConditionDecay g ∧
    (∫ x, ‖g x‖^2) = (∫ x, ‖u x‖^2) / (ν^2*r) ∧
    ∀ w q, NavierStokesExistenceAndSmoothnessRn 1 g 0 w q →
      NavierStokesExistenceAndSmoothnessRn ν u 0
        (fun x t => (ν/r) • w (r⁻¹ • x) ((ν/r^2)*t))
        (fun x t => (ν/r)^2 * q (r⁻¹ • x) ((ν/r^2)*t))

/-- The supercritical small-energy problem at one fixed viscosity. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ³ → ℝ³, InitialVelocityConditionDecay g →
    (∫ x, ‖g x‖^2) < ε → ∃ w q, NavierStokesExistenceAndSmoothnessRn 1 g 0 w q

theorem main : H1 → H2 → type_of% @NavierStokes.navier_stokes_existence_and_smoothness_R3 := by
  rintro scale ⟨ε,he,small⟩ ν hn u hu
  let E := ∫ x, ‖u x‖^2
  let r := max 1 (E/(ε*ν^2) + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have ep : E/(ε*ν^2) < r :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have pos : 0 < r := by linarith
  have en : E/(ν^2*r) < ε := by
    rw [div_lt_iff₀ (by positivity)] at ep ⊢
    linarith
  obtain ⟨hg,eq,back⟩ := scale ν hn u hu r hr
  obtain ⟨w,q,h⟩ := small _ hg (eq.trans_lt en)
  exact ⟨_,_,back w q h⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R3

