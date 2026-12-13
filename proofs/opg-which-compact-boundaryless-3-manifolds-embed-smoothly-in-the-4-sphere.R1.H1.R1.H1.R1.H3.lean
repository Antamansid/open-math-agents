import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1
import Mathlib

/-! A positive ambient volume coefficient forces positive Jacobians. -/
namespace AmbientOrientation
open Filter Manifold
open scoped Topology Manifold ContDiff
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem form_det (B : AlternatingMap ℝ (Euclidean 3) ℝ (Fin 3))
    (L : Euclidean 3 →L[ℝ] Euclidean 3) :
    B (fun i => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    B (EuclideanSpace.basisFun (Fin 3) ℝ) * L.det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change B (L.toLinearMap ∘ b) = B b * LinearMap.det L.toLinearMap
  conv_lhs => rw [B.eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply,Module.Basis.det_comp,b.det_self,mul_one,smul_eq_mul]

theorem jacobian :
  ∀ (M : Type) [TopologicalSpace M] (c : ChartedSpace (Euclidean 3) M)
    (F : M → Euclidean 5) (vol : M → AlternatingMap ℝ (Euclidean 5) ℝ (Fin 3)),
    let J := fun (e : OpenPartialHomeomorph M (Euclidean 3)) (y : Euclidean 3) =>
      vol (e.symm y) (fun i => fderiv ℝ (F ∘ e.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) →
    (∀ e ∈ c.atlas, DifferentiableOn ℝ (F ∘ e.symm) e.target) →
    (∀ e ∈ c.atlas, ∀ y ∈ e.target, 0 < J e y) →
    ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
      0 < ContinuousLinearMap.det (fderiv ℝ (e.symm.trans e') y) := by
  intro M _ c F vol J hs hd hp e he e' he' y hy
  let t := e.symm.trans e'
  have hy0 : y ∈ t.source := hy
  have ht : DifferentiableAt ℝ t y :=
    ((hs e he e' he').differentiableOn (by simp) y hy).differentiableAt
      (t.open_source.mem_nhds hy0)
  have hy' : t y ∈ e'.target := e'.map_source hy.2
  have hf := (hd e' he' _ hy').differentiableAt (e'.open_target.mem_nhds hy')
  have hh : F ∘ e.symm =ᶠ[𝓝 y] (F ∘ e'.symm) ∘ t := by
    filter_upwards [t.open_source.mem_nhds hy0] with z hz
    change F (e.symm z) = F (e'.symm (e' (e.symm z)))
    exact congrArg F (e'.left_inv (x := e.symm z) hz.2).symm
  have hc : e'.symm (t y) = e.symm y := e'.left_inv hy.2
  have hchain := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf ht] at hchain
  have hmul : J e y = J e' (t y) * (fderiv ℝ t y).det := by
    unfold J
    rw [hchain,hc]
    exact form_det ((vol (e.symm y)).compLinearMap
      (fderiv ℝ (F ∘ e'.symm) (t y)).toLinearMap) (fderiv ℝ t y)
  have h := hp e he y hy.1
  rw [hmul] at h
  exact pos_of_mul_pos_right h (hp e' he' _ hy').le

end AmbientOrientation

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1.H3 := AmbientOrientation.jacobian
