import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1
import Mathlib

/-! Locally correct the signs of ambient three-form coefficients.
Use restricted charts postcomposed with the identity or central reflection.
No connectedness of a chart domain is assumed. -/
namespace AmbientOrientation
open Filter Manifold
open scoped Topology Manifold ContDiff
noncomputable section
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev E := Euclidean 3

def L (b : Bool) : E →L[ℝ] E :=
  if b then -ContinuousLinearMap.id ℝ E else ContinuousLinearMap.id ℝ E

def flip (b : Bool) : OpenPartialHomeomorph E E :=
  (if b then Homeomorph.neg E else Homeomorph.refl E).toOpenPartialHomeomorph

lemma back (b : Bool) : ⇑(flip b).symm = ⇑(L b) := by cases b <;> rfl

variable {M : Type} [TopologicalSpace M]

def adjust (e : OpenPartialHomeomorph M E) (s : Set E) (b : Bool) :=
  ((e.symm.restr s).symm).trans (flip b)

lemma adjust_out (e : OpenPartialHomeomorph M E) (s : Set E) (b : Bool) (x : M) :
    adjust e s b x = L b (e x) := by
  cases b <;> rfl

lemma adjust_in (e : OpenPartialHomeomorph M E) (s : Set E) (b : Bool) (x : E) :
    (adjust e s b).symm x = e.symm (L b x) := by
  cases b <;> rfl

lemma source_info {e : OpenPartialHomeomorph M E} {s : Set E} {b : Bool} (x : M) :
    x ∈ (adjust e s b).source ↔ x ∈ e.source ∧ e x ∈ interior s := by
  cases b <;> simp [adjust, flip]

lemma target_info {e : OpenPartialHomeomorph M E} {s : Set E} {b : Bool} {y : E}
    (hy : y ∈ (adjust e s b).target) : L b y ∈ e.target ∧ L b y ∈ s := by
  have hh : L b y ∈ (e.symm.restr s).source := by
    rw [← back b]
    exact hy.2
  rw [OpenPartialHomeomorph.restr_source] at hh
  exact ⟨hh.1,interior_subset hh.2⟩

lemma smooth_change (e e' : OpenPartialHomeomorph M E) (s t : Set E) (b d : Bool)
    (h : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) :
    ContDiffOn ℝ ∞ ((adjust e s b).symm.trans (adjust e' t d))
      ((adjust e s b).symm.trans (adjust e' t d)).source := by
  let T := (adjust e s b).symm.trans (adjust e' t d)
  have he : ⇑T = (L d) ∘ (e.symm.trans e') ∘ (L b) := by
    ext x
    simp only [T,OpenPartialHomeomorph.trans_apply,adjust_out,adjust_in,Function.comp_apply]
  have hm : Set.MapsTo (L b) T.source (e.symm.trans e').source := by
    intro x hx
    refine ⟨(target_info (e:=e) (s:=s) (b:=b) hx.1).1, ?_⟩
    have hu : (adjust e s b).symm x ∈ (adjust e' t d).source := hx.2
    rw [adjust_in] at hu
    exact ((source_info _).mp hu).1
  change ContDiffOn ℝ ∞ T T.source
  rw [he]
  exact (L d).contDiff.comp_contDiffOn (h.comp (L b).contDiff.contDiffOn hm)

def orient (b : Bool) (x : ℝ) := if b then -x else x

lemma volume_flip (vol : AlternatingMap ℝ (Euclidean 5) ℝ (Fin 3))
    (D : E →L[ℝ] Euclidean 5) (b : Bool) :
    vol (fun i => D (L b (EuclideanSpace.basisFun (Fin 3) ℝ i))) =
      orient b (vol (fun i => D (EuclideanSpace.basisFun (Fin 3) ℝ i))) := by
  cases b
  · rfl
  · simpa [orient, L,show (-1:ℝ)^3 = -1 by norm_num] using vol.map_smul_univ (fun _ => (-1:ℝ))
      (fun i => D (EuclideanSpace.basisFun (Fin 3) ℝ i))

theorem refineAtlas :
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
      (∀ e ∈ c'.atlas, ∀ y ∈ e.target, 0 < J e y) := by
  classical
  intro X _ c F vol J smooth diff coeff
  let e := fun x : X => c.chartAt x
  let b := fun x : X => decide (J (e x) (e x x) < 0)
  let s := fun x : X => {y : E | 0 < orient (b x) (J (e x) y)}
  let a := fun x => adjust (e x) (s x) (b x)
  have he (x : X) : e x ∈ c.atlas := c.chart_mem_atlas x
  have ha (x : X) : x ∈ (a x).source := by
    have hx : x ∈ (e x).source := c.mem_chart_source x
    have hy := (e x).map_source hx
    have hn := (coeff _ (he x)).2 _ hy
    have hj := (coeff _ (he x)).1.continuousAt ((e x).open_target.mem_nhds hy)
    refine (source_info x).mpr ⟨hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    rcases lt_or_gt_of_ne hn with h|h
    · have h0 : b x = true := decide_eq_true h
      filter_upwards [hj.eventually (gt_mem_nhds h)] with y h'
      change 0 < orient (b x) (J (e x) y)
      simpa [h0,orient]
    · have h0 : b x = false := decide_eq_false h.not_gt
      filter_upwards [hj.eventually (lt_mem_nhds h)] with y h'
      change 0 < orient (b x) (J (e x) y)
      simpa [h0,orient]
  let d : ChartedSpace E X := ⟨Set.range a,a,ha,fun x => Set.mem_range_self x⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact smooth_change _ _ _ _ _ _ (smooth _ (he x) _ (he y))
  · rintro _ ⟨x,rfl⟩ y hy
    have h1 := (target_info (e:=e x) (s:=s x) (b:=b x) hy).1
    have h2 := (diff _ (he x) _ h1).differentiableAt ((e x).open_target.mem_nhds h1)
    have h3 : F ∘ (a x).symm = (F ∘ (e x).symm) ∘ (L (b x)) := by
      funext z
      simp only [Function.comp_apply,a,adjust_in]
    rw [h3]
    exact (h2.comp y (L (b x)).differentiableAt).differentiableWithinAt
  · rintro _ ⟨x,rfl⟩ y hy
    obtain ⟨h1,hs⟩ := target_info (e:=e x) (s:=s x) (b:=b x) hy
    have h2 := (diff _ (he x) _ h1).differentiableAt ((e x).open_target.mem_nhds h1)
    have h3 : F ∘ (a x).symm = (F ∘ (e x).symm) ∘ (L (b x)) := by
      funext z
      simp only [Function.comp_apply,a,adjust_in]
    change 0 < J (a x) y
    unfold J
    rw [h3,fderiv_comp _ h2 (L (b x)).differentiableAt, ContinuousLinearMap.fderiv]
    rw [show (a x).symm y = (e x).symm (L (b x) y) from adjust_in _ _ _ _]
    simp only [ContinuousLinearMap.comp_apply,volume_flip]
    exact hs

end
end AmbientOrientation

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R1_H1_R1.H2 := AmbientOrientation.refineAtlas
