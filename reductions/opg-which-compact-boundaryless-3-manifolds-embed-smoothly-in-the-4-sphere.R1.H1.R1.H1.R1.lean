import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1
import Mathlib

/-!
Top-form criterion for the orientation of a three-dimensional hypersurface.
H1 is the geometric input. A continuous transverse normal along the embedding
in S⁴ would give vol by inserting the radius and the normal in the ambient
volume form. Only continuity and nonvanishing of the pulled-back coefficients
are requested. There is no global choice of chart signs in H1.

H2 turns those coefficients positive by local restriction and central
reflection in three dimensions. H3 proves positivity of the transition
determinants by comparing the two evaluations of the same ambient form.
-/

namespace OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1
open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere Manifold
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
    let M := Realization code
    ∃ (c : ChartedSpace (Euclidean 3) M) (F : M → Euclidean 5) (vol : M → AlternatingMap ℝ (Euclidean 5) ℝ (Fin 3)),
    let J := fun (e : OpenPartialHomeomorph M (Euclidean 3)) (y : Euclidean 3) =>
      vol (e.symm y) (fun i => fderiv ℝ (F ∘ e.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) ∧
    (∀ e ∈ c.atlas, DifferentiableOn ℝ (F ∘ e.symm) e.target) ∧
    (∀ e ∈ c.atlas, ContinuousOn (J e) e.target ∧ ∀ y ∈ e.target, J e y ≠ 0)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (c : ChartedSpace (Euclidean 3) M)
    (F : M → Euclidean 5) (vol : M → AlternatingMap ℝ (Euclidean 5) ℝ (Fin 3)),
    let J := fun (e : OpenPartialHomeomorph M (Euclidean 3)) (y : Euclidean 3) =>
      vol (e.symm y) (fun i => fderiv ℝ (F ∘ e.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) →
    (∀ e ∈ c.atlas, DifferentiableOn ℝ (F ∘ e.symm) e.target) →
    (∀ e ∈ c.atlas, ContinuousOn (J e) e.target ∧ ∀ y ∈ e.target, J e y ≠ 0) →
    ∃ c' : ChartedSpace (Euclidean 3) M,
      (∀ e ∈ c'.atlas, ∀ e' ∈ c'.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) ∧
      (∀ e ∈ c'.atlas, DifferentiableOn ℝ (F ∘ e.symm) e.target) ∧
      (∀ e ∈ c'.atlas, ∀ y ∈ e.target, 0 < J e y)

def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (c : ChartedSpace (Euclidean 3) M)
    (F : M → Euclidean 5) (vol : M → AlternatingMap ℝ (Euclidean 5) ℝ (Fin 3)),
    let J := fun (e : OpenPartialHomeomorph M (Euclidean 3)) (y : Euclidean 3) =>
      vol (e.symm y) (fun i => fderiv ℝ (F ∘ e.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) →
    (∀ e ∈ c.atlas, DifferentiableOn ℝ (F ∘ e.symm) e.target) →
    (∀ e ∈ c.atlas, ∀ y ∈ e.target, 0 < J e y) →
    ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, ∀ y ∈ (e.symm.trans e').source,
      0 < ContinuousLinearMap.det (fderiv ℝ (e.symm.trans e') y)

theorem main : H1 → H2 → H3 → OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1.H1 := by
  intro geom refineAtlas jac code hc he
  obtain ⟨c,F,vol,hs,hd,hj⟩ := geom code hc he
  obtain ⟨a,hs',hd',hp⟩ := refineAtlas _ c F vol hs hd hj
  refine ⟨a,?_,jac _ a F vol hs' hd' hp⟩
  let _ := a
  apply isManifold_of_contDiffOn
  intro u v hu hv
  exact (hs' u hu v hv).mono (fun y hy => hy.1)

end OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1
