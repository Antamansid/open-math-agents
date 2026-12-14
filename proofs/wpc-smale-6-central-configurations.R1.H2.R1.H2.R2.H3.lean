import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2
import Mathlib
/-!
A second-order necessary condition at an accumulation point of a level
set. The proof uses normalized secants, without assuming a differentiable
arc of solutions or a nonsingular Jacobian.
-/
namespace SecantTest
open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma estimate {x : E} {f : E → F} {P : FormalMultilinearSeries ℝ E F}
    (hf : HasFPowerSeriesAt f P x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝 (0:E), f (x+h) = f x →
      ‖P 1 (fun _ => h) + P 2 (fun _ => h)‖ ≤ C * ‖h‖^3 := by
  obtain ⟨C,hC,h⟩ := (hf.isBigO_sub_partialSum_pow 3).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound] with v hv
  intro he
  change ‖f (x+v) - P.partialSum 3 v‖ ≤ C * ‖‖v‖^3‖ at hv
  simpa only [he,FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,hf.coeff_zero,add_assoc,sub_add_cancel_left,
    norm_neg,Real.norm_eq_abs,abs_pow,abs_norm] using hv

lemma scale (P : FormalMultilinearSeries ℝ E F) (C : ℝ) (t : ℝ) (v : E)
    (ht : 0 < t) (hv : ‖v‖ = 1)
    (h : ‖P 1 (fun _ => t • v) + P 2 (fun _ => t • v)‖ ≤ C * ‖t • v‖^3) :
    ‖t⁻¹ • P 1 (fun _ => v) + P 2 (fun _ => v)‖ ≤ C*t := by
  have hh (i : ℕ) : P i (fun _ => t • v) = t^i • P i (fun _ => v) := by
    simpa using (P i).map_smul_univ (fun _ => t) (fun _ => v)
  rw [hh 1, hh 2, pow_one, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [← Real.norm_of_nonneg (sq_nonneg t), ← norm_smul, smul_add, smul_smul,
    show t^2*t⁻¹=t by field_simp, Real.norm_of_nonneg (sq_nonneg t)]
  exact h.trans_eq (by ring)


variable [FiniteDimensional ℝ E]

lemma secant {S : Set E} {x : E} (hx : AccPt x (𝓟 S)) :
    ∃ (v : E) (t : ℕ → ℝ) (u : ℕ → E), ‖v‖ = 1 ∧ Tendsto u atTop (𝓝 v) ∧
      Tendsto t atTop (𝓝 0) ∧ ∀ j, 0 < t j ∧ ‖u j‖ = 1 ∧ x + t j • u j ∈ S := by
  obtain ⟨y,hy,hs⟩ := exists_seq_forall_of_frequently (accPt_iff_frequently.mp hx)
  let d := fun j => y j - x
  let r := fun j => ‖d j‖
  let w := fun j => (r j)⁻¹ • d j
  have hr (j : ℕ) : 0 < r j := norm_pos_iff.mpr (sub_ne_zero.mpr (hs j).1)
  have hw (j : ℕ) : ‖w j‖ = 1 := by
    dsimp only [w]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr j).le)]
    exact inv_mul_cancel₀ (hr j).ne'
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq
    (x:=w) (fun j => by simpa [Metric.mem_sphere] using hw j)
  have ht : Tendsto r atTop (𝓝 0) := by simpa [r,d] using (hy.sub_const x).norm
  refine ⟨v,r ∘ φ,w ∘ φ,by simpa [Metric.mem_sphere] using hv,hlim,
    ht.comp hφ.tendsto_atTop,fun j => ⟨hr _,hw _,?_⟩⟩
  simp only [Function.comp_apply,w,smul_inv_smul₀ (hr (φ j)).ne',d,add_sub_cancel]
  simpa [add_comm] using (hs (φ j)).2

theorem obstruction {S : Set E} {f : E → F} {x : E} {P : FormalMultilinearSeries ℝ E F}
    (hx : AccPt x (𝓟 S)) (hf : HasFPowerSeriesAt f P x) (hS : ∀ y ∈ S, f y = f x) :
    ∃ v w : E, ‖v‖ = 1 ∧ P 1 (fun _ => v) = 0 ∧
      P 1 (fun _ => w) + P 2 (fun _ => v) = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ x ∧ ‖y-x‖ < ε ∧
        ‖(‖y-x‖ : ℝ)⁻¹ • (y-x) - v‖ < ε := by
  obtain ⟨v,t,u,hv,hu,ht,hs⟩ := secant hx
  obtain ⟨C,hC,he⟩ := estimate hf
  let L : E →L[ℝ] F := continuousMultilinearCurryFin1 ℝ E F (P 1)
  have hL (z : E) : L z = P 1 (fun _ => z) := by
    rw [show L = _ from rfl,continuousMultilinearCurryFin1_apply]
    congr 1
  let Q := fun z : E => P 2 (fun _ => z)
  have hQ : Continuous Q := (P 2).cont.comp (continuous_pi fun _ => continuous_id)
  let e := fun j => (t j)⁻¹ • L (u j) + Q (u j)
  have he0 : Tendsto e atTop (𝓝 0) := by
    have htu : Tendsto (fun j => t j • u j) atTop (𝓝 0) := by simpa using ht.smul hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun j => C*t j) atTop (𝓝 0) by simpa using ht.const_mul C)
    filter_upwards [htu.eventually he] with j hj
    dsimp only [e,Q]
    rw [hL]
    exact scale P C _ _ (hs j).1 (hs j).2.1 (hj (hS _ (hs j).2.2))
  have hl : Tendsto (fun j => (t j)⁻¹ • L (u j)) atTop (𝓝 (-Q v)) := by
    simpa [e,Function.comp_def] using he0.sub ((hQ.tendsto v).comp hu)
  have hker : L v = 0 := by
    have h0 : Tendsto (fun j => L (u j)) atTop (𝓝 0) := by
      simpa only [zero_smul,smul_inv_smul₀ (hs _).1.ne'] using ht.smul hl
    exact tendsto_nhds_unique ((L.continuous.tendsto v).comp hu) h0
  have hmem : -Q v ∈ LinearMap.range L.toLinearMap := by
    apply (LinearMap.range L.toLinearMap).closed_of_finiteDimensional.mem_of_tendsto hl
    exact Eventually.of_forall fun j => ⟨(t j)⁻¹ • u j, by simp⟩
  obtain ⟨w,hw⟩ := hmem
  refine ⟨v,w,hv,(hL v).symm.trans hker,?_,?_⟩
  · rw [← hL]
    exact eq_neg_iff_add_eq_zero.mp hw
  intro ε hε
  obtain ⟨j,hj,hj'⟩ := ((ht.eventually (gt_mem_nhds hε)).and
    (hu.eventually (Metric.ball_mem_nhds v hε))).exists
  obtain ⟨hp,hu',hmem'⟩ := hs j
  refine ⟨x+t j • u j,hmem',?_⟩
  have hn : ‖t j • u j‖ = t j := by rw [norm_smul,hu',mul_one,Real.norm_of_nonneg hp.le]
  have hz : t j • u j ≠ 0 := norm_pos_iff.mp (by rwa [hn])
  rw [add_sub_cancel_left,hn,inv_smul_smul₀ hp.ne']
  exact ⟨by simpa using hz,hj,by simpa [Metric.mem_ball,dist_eq_norm] using hj'⟩


theorem compact_test (S : Set E) (f : E → F) (hc : IsCompact S)
    (hz : ∀ x ∈ S, f x = 0) (ha : ∀ x ∈ S, AnalyticAt ℝ f x)
    (ht : ∀ x ∈ S, ∀ P : FormalMultilinearSeries ℝ E F, HasFPowerSeriesAt f P x →
      ∀ v w : E, ‖v‖ = 1 → P 1 (fun _ => v) = 0 →
        P 1 (fun _ => w) + P 2 (fun _ => v) = 0 →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, y ≠ x → ‖y-x‖ < ε →
          ε ≤ ‖(‖y-x‖ : ℝ)⁻¹ • (y-x) - v‖) : S.Finite := by
  by_contra hinf
  obtain ⟨x,hx,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hc (Set.Subset.refl _)
  obtain ⟨P,hP⟩ := ha x hx
  obtain ⟨v,w,hv,hl,hq,hn⟩ := obstruction hacc hP (fun y hy => (hz y hy).trans (hz x hx).symm)
  obtain ⟨ε,hε,he⟩ := ht x hx P hP v w hv hl hq
  obtain ⟨y,hy,hne,hd,hv'⟩ := hn ε hε
  exact hv'.not_ge (he y hy hne hd)

end SecantTest

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R2.H3 := by
  intro E F _ _ _ _ _
  exact SecantTest.compact_test
