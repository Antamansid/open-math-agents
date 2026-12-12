import OMAReductions.R_DeGiorgi_DeGiorgi_five_R1_H1_R1

/-! Positive vertical crossing and a local estimate for the Allen-Cahn equation. -/
open ContDiff EuclideanGeometry InnerProductSpace Metric Filter Set
open scoped Gradient Laplacian Topology
open OMA.R_DeGiorgi_DeGiorgi_five_R1

namespace BallEstimate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DeGiorgi.DeGiorgi_five.R1.lean (via LTS Wiki)
-- Local version of laplacian_min by @mucoucah and contributors to the parent file.
theorem localMin {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ^n}
    (hm : IsLocalMin f x) : 0 ≤ (Δ f) x := by
  rw [trace_lines hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let g (t : ℝ) := f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hmin : IsLocalMin g 0 := by
    let l (t : ℝ) := x + t • (EuclideanSpace.basisFun (Fin n) ℝ i)
    have h : IsLocalMin f (l 0) := by simpa [l] using hm
    exact h.comp_continuous (g := l) (by unfold l; fun_prop)
  by_contra! h
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc.continuousAt
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  exact (not_lt_of_ge hz.ge) h


theorem lap (c R : ℝ) (x : ℝ^5) :
    (Δ (fun y : ℝ^5 => c * (R^2 - ‖y‖^2)^2)) x =
      c * (8*‖x‖^2 - 20*(R^2 - ‖x‖^2)) := by
  have eq := radial_laplacian (g := fun z => c * (R^2 - z)^2)
    (d := fun z => -2*c*(R^2 - z)) (dd := fun _ => 2*c)
    (by fun_prop)
    (fun z => by
      apply ((((hasDerivAt_id z).const_sub (R^2)).pow 2).const_mul c).congr_deriv
      simp only [id_eq]
      ring)
    (fun z => by
      apply (((hasDerivAt_id z).const_sub (R^2)).const_mul (-2*c)).congr_deriv
      ring) x
  rw [eq]
  push_cast
  ring

theorem scalar {T r c a b : ℝ} (hc : 0 < c) (hb : 0 < b) (le : b ≤ a) (ha : a ≤ 1)
    (hit : b = c * (T-r)^2) (h : c*(8*r - 20*(T-r)) ≤ b^3-b) :
    2*T*(1-a^2) ≤ 49 := by
  have eq : b^3-b = c*((b^2-1)*(T-r)^2) := by
    calc
      _ = (b^2-1)*b := by ring
      _ = (b^2-1)*(c*(T-r)^2) := congrArg (fun z => (b^2-1)*z) hit
      _ = _ := by ring
  rw [eq] at h
  have z := (mul_le_mul_iff_right₀ hc).mp h
  have ab := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le le 2) (sq_nonneg (T-r))
  have ineq : (1-a^2)*(T-r)^2 ≤ 28*(T-r) - 8*T := by linarith
  have pos : 0 ≤ 1-a^2 := by nlinarith
  have bound := mul_le_mul_of_nonneg_left ineq pos
  linarith only [bound,sq_nonneg ((1-a^2)*(T-r)-14)]

theorem ballBound (u : ℝ^5 → ℝ) (hu : DeGiorgi.IsBoundedSolution u)
    (R : ℝ) (hr : 0 < R) (positive : ∀ y ∈ closedBall (0 : ℝ^5) R, 0 < u y) :
    2 * R^2 * (1-(u 0)^2) ≤ 49 := by
  let S := closedBall (0 : ℝ^5) R
  let B (y : ℝ^5) := (R^2 - ‖y‖^2)^2
  have smooth : ContDiff ℝ 2 B :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2
  have h0 : (0 : ℝ^5) ∈ S := mem_closedBall_self hr.le
  have u0 := positive 0 h0
  have cont : ContinuousOn (fun y => B y / u y) S :=
    smooth.continuous.continuousOn.div hu.regular.continuous.continuousOn
      fun y hy => (positive y hy).ne'
  obtain ⟨x,hx,maxi⟩ := (isCompact_closedBall (0 : ℝ^5) R).exists_isMaxOn ⟨0,h0⟩ cont
  have ux := positive x hx
  have b0 : 0 < B 0 := by simp [B]; positivity
  have mx : B 0 / u 0 ≤ B x / u x := maxi h0
  have bx : 0 < B x := (div_pos_iff_of_pos_right ux).mp ((div_pos b0 u0).trans_le mx)
  have nx : ‖x‖ < R := by
    have le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
    apply lt_of_le_of_ne le
    intro he
    simp [B,he] at bx
  let c := u x / B x
  have hc : 0 < c := div_pos ux bx
  have hit : u x = c * B x := (div_mul_cancel₀ _ bx.ne').symm
  have dom (y : ℝ^5) (hy : y ∈ S) : c * B y ≤ u y := by
    have e := (div_le_div_iff₀ (positive y hy) ux).mp (show B y / u y ≤ B x / u x from maxi hy)
    unfold c
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ bx).mpr (by linarith)
  have le : u x ≤ u 0 := by
    have q : ‖x‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) nx.le _
    have b : B x ≤ B 0 := by
      unfold B
      rw [norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
      exact pow_le_pow_left₀ (sub_nonneg.mpr q) (sub_le_self _ (sq_nonneg _)) _
    rw [hit]
    exact (mul_le_mul_of_nonneg_left b hc.le).trans (dom 0 h0)
  let f (z : ℝ^5) := c * (R^2 - ‖z‖^2)^2
  have hf : ContDiff ℝ 2 f := contDiff_const.mul smooth
  have hmin : IsLocalMin (u-f) x := by
    have mem : S ∈ 𝓝 x := closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball] using nx)
    filter_upwards [mem] with y hy
    change u x - c * B x ≤ u y - c * B y
    rw [← hit,sub_self]
    exact sub_nonneg.mpr (dom y hy)
  have hL := localMin (hu.regular.sub hf) hmin
  change 0 ≤ (Δ (u-f)) x at hL
  rw [hu.regular.contDiffAt.laplacian_sub hf.contDiffAt] at hL
  have l : (Δ f) x = c * (8*‖x‖^2 - 20*(R^2-‖x‖^2)) := lap c R x
  exact scalar hc ux le (le_one_of_isBoundedSolution hu 0) hit (by linarith [hu.solution x])

end BallEstimate

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_five_R1_H1_R1.H2 := by
  exact BallEstimate.ballBound

