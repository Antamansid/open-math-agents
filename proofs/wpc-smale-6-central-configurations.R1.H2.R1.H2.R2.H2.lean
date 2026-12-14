import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2
import Mathlib

namespace CentralForce

theorem analytic (k : ℕ) (m : Fin (k+3) → ℝ) (p : Fin (k+3) → ℂ)
    (hp : Function.Injective p) :
    let A := fun (q : Fin (k+3) → ℂ) (i : Fin (k+3)) =>
      ∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)
    let F := fun q : Fin (k+3) → ℂ =>
      ((fun i => A q i - A q 0 - (A q 1 - A q 0).re • q i), q 0, q 1 - 1)
    AnalyticAt ℝ F p := by
  intro A F
  have he (i : Fin (k+3)) : ContDiffAt ℝ ⊤ (fun q : Fin (k+3) → ℂ => q i) p := by fun_prop
  have hd (i : Fin (k+3)) : ContDiffAt ℝ ⊤ (fun q => A q i) p := by
    unfold A
    apply ContDiffAt.sum
    intro j hj
    have hn : p j - p i ≠ 0 := sub_ne_zero.mpr (hp.ne (Finset.ne_of_mem_erase hj))
    have hu := (he j).sub (he i)
    have hnorm := hu.norm ℝ hn
    exact (contDiffAt_const.div (hnorm.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul hu
  have hl : ContDiffAt ℝ ⊤ (fun q => (A q 1 - A q 0).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p ((hd 1).sub (hd 0))
  apply ContDiffAt.analyticAt
  refine ContDiffAt.prodMk ?_ ((he 0).prodMk ((he 1).sub contDiffAt_const))
  apply contDiffAt_pi.mpr
  intro i
  exact ((hd i).sub (hd 0)).sub (hl.smul (he i))

end CentralForce
theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2.H2 := CentralForce.analytic
