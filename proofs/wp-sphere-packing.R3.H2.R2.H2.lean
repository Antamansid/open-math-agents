import OMAReductions.R_wp_sphere_packing_R3_H2_R2
/-! An explicit compact ball that fits inside the remaining radial increment. -/
open MeasureTheory OMA.R_wp_sphere_packing_R3
open scoped ENNReal Pointwise

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H2_R2.H2 := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 0.7089
  refine ⟨B,isCompact_closedBall _ _,?_,?_⟩
  · have hh := Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 5))
      (show (0:ℝ) ≤ 0.7089 by norm_num)
    have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 0.7089)).toReal =
        (0.7089 : ℝ)^5 * (8 * Real.pi ^ 2 / 15) := by
      rw [hh,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
        vol_ball5]
    apply le_trans _ (measure_mono (Metric.ball_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 5))) (ε := 0.7089)))
    rw [ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne,hball]
    nlinarith [Real.pi_gt_d4]
  intro x z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  rw [Metric.mem_ball]
  have h := dist_add_add_le u v x (0 : EuclideanSpace ℝ (Fin 5))
  rw [add_zero] at h
  have ha := Metric.mem_closedBall.mp hu
  have hb := Metric.mem_closedBall.mp hv
  change dist (u+v) x < 2
  linarith
