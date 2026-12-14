import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1
import Mathlib

/-!
Test only directions that pass the second-order compatibility equations.
A kernel direction alone is insufficient. We do not assume the absence
of singular isolated solutions. H1 is the compactness input (compare
the argument in PR 268935). H4 is the remaining directional exclusion.
-/
namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2
open OMA.S_wpc_smale_6_central_configurations

def H1 : Prop :=
  ∀ (k : ℕ) (m : Fin (k+3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    let S := {q : Fin (k+3) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}
    IsCompact S

/-- Analyticity of the force residual away from collisions. -/
def H2 : Prop :=
  ∀ (k : ℕ) (m : Fin (k+3) → ℝ) (p : Fin (k+3) → ℂ), Function.Injective p →
    let A := fun (q : Fin (k+3) → ℂ) (i : Fin (k+3)) =>
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)
    let F := fun q : Fin (k+3) → ℂ =>
      ((fun i => A q i - A q 0 - (A q 1 - A q 0).re • q i), q 0, q 1 - 1)
    AnalyticAt ℝ F p

/-- Compact zero sets and compatible second-order directions. -/
def H3 : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (S : Set E) (f : E → F), IsCompact S → (∀ x ∈ S, f x = 0) →
    (∀ x ∈ S, AnalyticAt ℝ f x) →
    (∀ x ∈ S, ∀ P : FormalMultilinearSeries ℝ E F, HasFPowerSeriesAt f P x →
      ∀ v w : E, ‖v‖ = 1 → P 1 (fun _ => v) = 0 →
        P 1 (fun _ => w) + P 2 (fun _ => v) = 0 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, y ≠ x → ‖y-x‖ < ε →
          ε ≤ ‖(‖y-x‖ : ℝ)⁻¹ • (y-x) - v‖) → S.Finite

/-- Exclude a cone only around a unit kernel vector whose quadratic
coefficient can be canceled by the linear image. -/
def H4 : Prop :=
  ∀ (k : ℕ) (m : Fin (k+3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    let S := {q : Fin (k+3) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}
    let A := fun (q : Fin (k+3) → ℂ) (i : Fin (k+3)) =>
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)
    let F := fun q : Fin (k+3) → ℂ =>
      ((fun i => A q i - A q 0 - (A q 1 - A q 0).re • q i), q 0, q 1 - 1)
    ∀ x ∈ S, ∀ P : FormalMultilinearSeries ℝ (Fin (k+3) → ℂ) ((Fin (k+3) → ℂ) × ℂ × ℂ),
      HasFPowerSeriesAt F P x → ∀ v w : Fin (k+3) → ℂ, ‖v‖ = 1 →
        P 1 (fun _ => v) = 0 → P 1 (fun _ => w) + P 2 (fun _ => v) = 0 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, y ≠ x → ‖y-x‖ < ε →
          ε ≤ ‖(‖y-x‖ : ℝ)⁻¹ • (y-x) - v‖

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H2 := by
  classical
  intro hc ha htest hdir k m hm hmass
  let S := {q : Fin (k+3) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}
  let A := fun (q : Fin (k+3) → ℂ) (i : Fin (k+3)) =>
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)
  let F := fun q : Fin (k+3) → ℂ =>
      ((fun i => A q i - A q 0 - (A q 1 - A q 0).re • q i), q 0, q 1 - 1)
  have hz : ∀ q ∈ S, F q = 0 := by
    rintro q ⟨⟨_,l,he⟩,h0,h1⟩
    have H (i : Fin (k+3)) : A q i - A q 0 = l • q i := by
      unfold A
      rw [he i, he 0, ← smul_sub, h0]
      simp
    have hl : (A q 1 - A q 0).re = l := by
      rw [H 1,h1,Complex.real_smul,mul_one,Complex.ofReal_re]
    dsimp only [F]
    rw [hl,h0,h1,sub_self]
    refine Prod.ext ?_ rfl
    funext i
    exact sub_eq_zero.mpr (H i)
  have hfin := htest _ _ S F (hc k m hm hmass) hz (fun p hp => ha k m p hp.1.1)
    (hdir k m hm hmass)
  exact ⟨hfin.toFinset,fun p hp h0 h1 => hfin.mem_toFinset.mpr ⟨hp,h0,h1⟩⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2
