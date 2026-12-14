import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R3
import Mathlib
open OMA.S_wpc_illumination_conjecture (CoveredBy)

namespace NetCover

lemma mix {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∃ z ∈ K, (s+b) • z = s • x + b • y := by
  have hp : 0 < s+b := by linarith
  refine ⟨_,hK hx hy (div_nonneg hs.le hp.le) (div_nonneg hb hp.le)
    (show s/(s+b)+b/(s+b)=1 by rw [← add_div,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

theorem inflate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {a : E} {r : ℝ} (hball : Metric.ball a r ⊆ K)
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {x y v : E} (hy : y ∈ K)
    (hd : dist x (s • y + v) < b*r) :
    ∃ z ∈ K, (s+b) • z + (v - b • a) = x := by
  let w := x-(s • y+v)
  have hw : ‖w‖ < b*r := by rw [dist_eq_norm] at hd; exact hd
  have hm : a + b⁻¹ • w ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb),inv_mul_lt_iff₀ hb]
    exact hw
  obtain ⟨z,hz,he⟩ := mix hK hy hm hs hb.le
  refine ⟨z,hz,?_⟩
  rw [he,smul_add,smul_inv_smul₀ hb.ne']
  unfold w
  abel

theorem expand (n m : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (a : EuclideanSpace ℝ (Fin n)) (r s b : ℝ) (_hr : 0 < r) (hball : Metric.ball a r ⊆ K)
    (hs : 0 < s) (hb : 0 < b) (hs1 : s+b < 1) (T : Set (EuclideanSpace ℝ (Fin n)))
    (hnet : ∀ x ∈ K, ∃ t ∈ T, dist x t < b*r)
    (hv : ∃ v : Fin m → EuclideanSpace ℝ (Fin n), ∀ t ∈ T, ∃ i, ∃ y ∈ K, s • y + v i = t) :
    CoveredBy K m := by
  obtain ⟨v,hv⟩ := hv
  refine ⟨fun _ => s+b,fun i => v i - b • a,fun _ => ⟨by linarith,hs1⟩,?_⟩
  intro x hx
  obtain ⟨t,ht,hd⟩ := hnet x hx
  obtain ⟨i,y,hy,he⟩ := hv t ht
  refine Set.mem_iUnion.mpr ⟨i,inflate hK hball hs hb hy ?_⟩
  rw [he]
  exact hd

end NetCover

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1_H2_R3.H2 := NetCover.expand

