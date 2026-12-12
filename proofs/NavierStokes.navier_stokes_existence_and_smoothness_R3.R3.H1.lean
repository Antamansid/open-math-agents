import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R3
/-! Parabolic scaling for the unforced whole-space problem. -/
open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

namespace ParabolicEnergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.lean (via LTS Wiki)
-- Reuse the two slice lemmas and adapt the time chain rule from R1.rescale.
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on `ℝ³ × [0,∞)` is smooth in space at every time `s ≥ 0`. -/
lemma slice_x {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) : ContDiff ℝ ∞ (fun x => w x s) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, s)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, hs⟩)
  exact contDiffOn_univ.mp this

/-- A function smooth on `ℝ³ × [0,∞)` is smooth in time on `[0,∞)` at every point. -/
lemma slice_t {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (fun t => w x t) (Ici 0) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)


lemma space {u : ℝ³ → F} (h : ContDiff ℝ ∞ u) (r : ℝ) :
    ContDiff ℝ ∞ (fun x => u (r • x)) := h.comp (contDiff_id.const_smul r)

lemma divScale {u : ℝ³ → ℝ³} (h : ContDiff ℝ ∞ u) (a r : ℝ) (x : ℝ³) :
    ∇⬝ (fun y => a • u (r • y)) x = a * (r * ∇⬝ u (r • x)) := by
  rw [divergence_smul a ((space h r).differentiable (by simp) x)]
  unfold divergence
  rw [fderiv_comp_smul]
  simp

lemma lapScale {u : ℝ³ → ℝ³} (h : ContDiff ℝ ∞ u) (r : ℝ) (x : ℝ³) :
    Δ (fun y => u (r • y)) x = r^2 • Δ u (r • x) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_comp_const_smul r (contDiff_infty.mp h 2),
    smul_apply,Finset.smul_sum]

lemma gradScale {p : ℝ³ → ℝ} (h : ContDiff ℝ ∞ p) (a r : ℝ) (x : ℝ³) :
    gradient (fun y => a * p (r • y)) x = a • r • gradient p (r • x) := by
  simp only [gradient]
  rw [fderiv_const_mul ((space h r).differentiable (by simp) x),fderiv_comp_smul]
  simp

theorem shrink {u : ℝ³ → ℝ³} (hu : InitialVelocityConditionDecay u)
    (a r : ℝ) (hr : 1 ≤ r) : InitialVelocityConditionDecay (fun x => a • u (r • x)) where
  div_free x := by rw [divScale hu.smooth,hu.div_free]; ring
  smooth := (space hu.smooth r).const_smul a
  decay m K := by
    obtain ⟨C,hC⟩ := hu.decay m (max K 0)
    have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    refine ⟨‖a‖ * (‖r^m‖ * C),fun x => ?_⟩
    change ‖iteratedFDeriv ℝ m (a • (fun x => u (r • x))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (space hu.smooth r) m).contDiffAt,
      iteratedFDeriv_comp_const_smul r (contDiff_infty.mp hu.smooth m),norm_smul,norm_smul,
      mul_div_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (hC _).trans
    apply div_le_div_of_nonneg_left hc (by positivity)
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ 1 + ‖x‖) (le_max_left K 0))
    apply Real.rpow_le_rpow (by positivity) _ (le_max_right _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)]
    nlinarith [norm_nonneg x]

lemma energy (u : ℝ³ → ℝ³) (a r : ℝ) (hr : 0 < r) :
    (∫ x, ‖a • u (r • x)‖^2) = a^2 * (r^3)⁻¹ * (∫ x, ‖u x‖^2) := by
  simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => ‖u x‖^2) r (hR := hr.le),finrank_euclideanSpace_fin,smul_eq_mul,mul_assoc]

theorem scale (ν : ℝ) (hn : 0 < ν) (u : ℝ³ → ℝ³) (r : ℝ) (hr : 0 < r)
    (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ)
    (h : NavierStokesExistenceAndSmoothnessRn 1 (fun x => (r/ν) • u (r • x)) 0 w q) :
    NavierStokesExistenceAndSmoothnessRn ν u 0
      (fun x t => (ν/r) • w (r⁻¹ • x) ((ν/r^2)*t))
      (fun x t => (ν/r)^2 * q (r⁻¹ • x) ((ν/r^2)*t)) := by
  let a := ν/r
  let b := ν/r^2
  let c := r⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have he : b = a*c := by unfold a b c; field_simp
  have hf : b = ν*c^2 := by unfold b c; field_simp
  have hv := h.velocity_smooth
  have hp := h.pressure_smooth
  let φ (z : ℝ³ × ℝ) := (c • z.1,b*z.2)
  have m : MapsTo φ (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun z hz => ⟨mem_univ _,mul_nonneg hb.le hz.2⟩
  have s : ContDiff ℝ ∞ φ :=
    (contDiff_fst.const_smul c).prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨⟨?_,?_,?_,(hv.comp s.contDiffOn m).const_smul a,
    (contDiffOn_const (c := a^2)).mul (hp.comp s.contDiffOn m)⟩,?_,?_⟩
  · intro x t ht
    have ts := mul_nonneg hb.le ht
    have dt : HasDerivWithinAt (fun z => w (c • x) z)
        (derivWithin (fun z => w (c • x) z) (Ici 0) (b*t)) (Ici 0) (b*t) :=
      ((slice_t hv _).differentiableOn (by simp) _ ts).hasDerivWithinAt
    have chain : HasDerivWithinAt (fun z : ℝ => b*z) b (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul b
    have der := ((dt.scomp t chain (fun z hz => mul_nonneg hb.le hz)).const_smul a).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
    let W (y : ℝ³) := w y (b*t)
    let Q (y : ℝ³) := q y (b*t)
    have hw : ContDiff ℝ ∞ W := slice_x hv ts
    have hq : ContDiff ℝ ∞ Q := slice_x hp ts
    have fd : fderiv ℝ (fun y => a • W (c • y)) x = a • c • fderiv ℝ W (c • x) := by
      rw [fderiv_fun_const_smul ((space hw c).differentiable (by simp) x),fderiv_comp_smul]
    have vl : Δ (fun y => a • W (c • y)) x = a • c^2 • Δ W (c • x) := by
      exact (laplacian_smul a (contDiff_infty.mp (space hw c) 2).contDiffAt).trans
        (congrArg (fun z : ℝ³ => a • z) (lapScale hw c x))
    have ns : derivWithin (fun z => w (c • x) z) (Ici 0) (b*t) +
        fderiv ℝ W (c • x) (W (c • x)) = Δ W (c • x) - gradient Q (c • x) := by
      simpa only [one_smul,Pi.zero_apply,add_zero] using h.navier_stokes (c • x) _ ts
    change derivWithin (a • (fun z => w (c • x) (b*z))) (Ici 0) t +
      fderiv ℝ (fun y => a • W (c • y)) x (a • W (c • x)) =
        ν • Δ (fun y => a • W (c • y)) x - gradient (fun y => a^2*Q (c • y)) x + 0
    change derivWithin (a • (fun z => w (c • x) (b*z))) (Ici 0) t =
      a • b • derivWithin (fun z => w (c • x) z) (Ici 0) (b*t) at der
    rw [der,fd,vl,gradScale hq,add_zero]
    simp only [smul_apply,map_smul,smul_smul]
    rw [show a*(a*c) = a*b by rw [he],
        show ν*(a*c^2) = a*b by rw [hf]; ring,
        show a^2*c = a*b by rw [he]; ring,← smul_add,← smul_sub,ns]
  · intro x t ht
    have ts := mul_nonneg hb.le ht
    change ∇⬝ (fun y => a • w (c • y) (b*t)) x = 0
    rw [divScale (slice_x hv ts),h.div_free _ _ ts,mul_zero,mul_zero]
  · intro x
    change (ν/r) • w (r⁻¹ • x) (b*0) = u x
    rw [mul_zero,h.initial_condition]
    simp only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [show ν/r*(r/ν) = 1 by field_simp,one_smul]
  · intro t ht
    have ts := mul_nonneg hb.le ht
    have sq := (h.integrable (b*t) ts).integrable_sq
    have hq := (integrable_comp_smul_iff volume (fun x => ‖w x (b*t)‖^2) hc.ne').mpr sq
    have cont : Continuous (fun x => ‖w (c • x) (b*t)‖) :=
      (space (slice_x hv ts) c).continuous.norm
    have lm := (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).mpr hq
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hn,abs_of_pos hr,a,b,c] using lm.const_mul a
  · obtain ⟨E,hE⟩ := h.globally_bounded_energy
    refine ⟨a^2*(c^3)⁻¹*E,fun t ht => ?_⟩
    change (∫ x, ‖a • w (c • x) (b*t)‖^2) < _
    rw [energy (fun x => w x (b*t)) a c hc]
    exact mul_lt_mul_of_pos_left (hE _ (mul_nonneg hb.le ht)) (by positivity)

end ParabolicEnergy

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R3.H1 := by
  intro ν hn u hu r hr
  have pos : 0 < r := by linarith
  refine ⟨ParabolicEnergy.shrink hu _ _ hr,?_,ParabolicEnergy.scale ν hn u r pos⟩
  rw [ParabolicEnergy.energy u (r/ν) r pos]
  field_simp

