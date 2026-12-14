import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib

/-! Simultaneous hyperplane witnesses by a homogeneous pencil and a dual eigenvalue bound. -/

namespace HodgePencil

open MvPolynomial
variable {σ ι : Type} [Fintype ι]

theorem high_degree [Fintype σ] (E : Set (MvPolynomial σ ℂ))
    (h : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ E, aeval z f = 0) → False) :
    ∃ d : ℕ, ∀ f ∈ homogeneousSubmodule σ ℂ d, f ∈ Ideal.span E := by
  let J := Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ))
  have sub : J ≤ (Ideal.span E).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,mem_vanishingIdeal_iff]
    intro z hz
    have he : z = 0 := by
      by_contra hn
      exact h z hn (fun f hf => mem_zeroLocus_iff.mp hz f (Ideal.subset_span hf))
    simp [he]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg sub (IsNoetherian.noetherian J)
  refine ⟨d,fun f hf => hd ?_⟩
  suffices ∀ n : ℕ, ∀ g ∈ homogeneousSubmodule σ ℂ n, g ∈ J ^ n from this _ f hf
  intro n
  induction n with
  | zero =>
    intro g _
    rw [pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    intro g hg
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at hg
    rw [pow_succ]
    refine Submodule.mul_induction_on hg (fun x hx y hy => Ideal.mul_mem_mul (ih x hx) ?_)
      (fun _ _ => Ideal.add_mem _)
    rw [homogeneousSubmodule_one_eq_span_X] at hy
    exact Submodule.span_le_restrictScalars ℂ (MvPolynomial σ ℂ) _ hy



theorem move (E : Set (MvPolynomial σ ℂ))
    (hE : ∀ f ∈ E, ∃ d, f.IsHomogeneous d)
    (L M : ι → MvPolynomial σ ℂ)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hM : ∀ i, (M i).IsHomogeneous 1)
    (d : ℕ) (f : MvPolynomial σ ℂ) (hf : f ∈ homogeneousSubmodule σ ℂ d)
    (h : f ∈ Ideal.span (E ∪ Set.range L)) :
    ∃ g ∈ homogeneousSubmodule σ ℂ d, ∀ (t : ℂ) (z : σ → ℂ),
      (∀ a ∈ E, aeval z a = 0) → (∀ i, aeval z (M i) = t * aeval z (L i)) →
      aeval z g = t * aeval z f := by
  classical
  let : GradedAlgebra (homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
  rw [Ideal.span_union] at h
  obtain ⟨r,hr,l,hl,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hl
  let w := ∑ i, c i * M i
  let P := GradedAlgebra.proj (homogeneousSubmodule σ ℂ) d
  refine ⟨P w, ((DirectSum.decompose (homogeneousSubmodule σ ℂ) w) d).property,?_⟩
  intro t z hz hm
  let F (i : ι) := M i - t • L i
  let J := Ideal.span (E ∪ Set.range F)
  have hj : Ideal.IsHomogeneous (homogeneousSubmodule σ ℂ) J := by
    apply Ideal.homogeneous_span
    rintro a (ha|⟨i,rfl⟩)
    · exact hE a ha
    · exact ⟨1,Submodule.sub_mem _ (hM i) (Submodule.smul_mem _ t (hL i))⟩
  have hr' : r ∈ J := Ideal.span_mono Set.subset_union_left hr
  have hs : ∑ i, c i * F i ∈ J := by
    apply Ideal.sum_mem
    exact fun i _ => J.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨i,rfl⟩))
  have hw : w - t • f ∈ J := by
    have eq : ∑ i, c i * F i = w - t • l := by
      simp only [F,mul_sub,mul_smul_comm,Finset.sum_sub_distrib,← Finset.smul_sum,hc,w]
    rw [eq] at hs
    rw [← he,smul_add,add_comm,← sub_sub]
    exact J.sub_mem hs (by rw [Algebra.smul_def]; exact J.mul_mem_left _ hr')
  have hp : P (w - t • f) ∈ J := hj d hw
  have hpf : P f = f := DirectSum.decompose_of_mem_same _ hf
  rw [map_sub,map_smul,hpf] at hp
  have sub : J ≤ RingHom.ker (aeval z : MvPolynomial σ ℂ →ₐ[ℂ] ℂ).toRingHom := by
    apply Ideal.span_le.mpr
    rintro a (ha|⟨i,rfl⟩)
    · exact hz _ ha
    · change aeval z (M i - t • L i) = 0
      rw [map_sub,map_smul,hm,smul_eq_mul,sub_self]
  have hv : aeval z (P w - t • f) = 0 := sub hp
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hv

theorem finite_bad [Fintype σ] (E : Set (MvPolynomial σ ℂ))
    (hE : ∀ f ∈ E, ∃ d, f.IsHomogeneous d)
    (L M : ι → MvPolynomial σ ℂ)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hM : ∀ i, (M i).IsHomogeneous 1)
    (base : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ E, aeval z f = 0) →
      ∃ i, aeval z (L i) ≠ 0) :
    {t : ℂ | ∃ z : σ → ℂ, z ≠ 0 ∧ (∀ f ∈ E, aeval z f = 0) ∧
      ∀ i, aeval z (M i) = t * aeval z (L i)}.Finite := by
  classical
  obtain ⟨d,hd⟩ := high_degree (E ∪ Set.range L) (by
    intro z hz h
    obtain ⟨i,hi⟩ := base z hz (fun f hf => h f (Or.inl hf))
    exact hi (h _ (Or.inr ⟨i,rfl⟩)))
  let V := homogeneousSubmodule σ ℂ d
  have : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ ℂ d)
  let B := Module.Free.chooseBasis ℂ V
  have replace (f : V) := move E hE L M hL hM d f.val f.property (hd _ f.property)
  choose g hg hr using replace
  let T : Module.End ℂ V := B.constr ℂ (fun i => (⟨g (B i),hg (B i)⟩ : V))
  apply (Module.End.finite_hasEigenvalue T.dualMap).subset
  rintro t ⟨z,hz,hE',ht⟩
  let ev : Module.Dual ℂ V := (aeval z : MvPolynomial σ ℂ →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ev)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply B.ext
    intro i
    rw [LinearMap.dualMap_apply]
    unfold T
    rw [Module.Basis.constr_basis]
    exact hr _ t z hE' ht
  · obtain ⟨i,hi⟩ := base z hz hE'
    have hpow : L i ^ d ∈ V := by
      exact (mem_homogeneousSubmodule ..).mpr (by simpa using (hL i).pow d)
    intro he
    have hzero := DFunLike.congr_fun he (⟨L i ^ d,hpow⟩ : V)
    change aeval z (L i ^ d) = 0 at hzero
    rw [map_pow] at hzero
    exact pow_ne_zero _ hi hzero

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1

noncomputable def form [Fintype σ] (l : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ i, C (l i) * X i

theorem form_one [Fintype σ] (l : σ → ℂ) : (form l).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

theorem eval_form [Fintype σ] (l z : σ → ℂ) :
    aeval z (form l) = ∑ i, l i * z i := by
  simp [form]

theorem finite_parameters {n k : ℕ} (A : Set (HSpace n)) (h : ProjAlg n A)
    (L M : Fin (k+1) → Fin (n+1) → ℂ)
    (hl : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A → ∃ j, (∑ i, L j i * z i) ≠ 0) :
    {t : ℂ | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z ∈ A ∧
        ∀ j, (∑ i, M j i * z i) = t * ∑ i, L j i * z i}.Finite := by
  obtain ⟨E,hE,he⟩ := h
  have good (z : Fin (n+1) → ℂ) (hz : z ≠ 0) (h0 : ∀ f ∈ E, aeval z f = 0) :
      ∃ j, aeval z (form (L j)) ≠ 0 := by
    have mem : projPt z ∈ A :=
      (he _).mpr ⟨z,hz,rfl,fun f hf => by simpa only [aeval_eq_eval] using h0 f hf⟩
    simpa only [eval_form] using hl z hz mem
  apply (finite_bad E hE (fun j => form (L j)) (fun j => form (M j))
    (fun j => form_one _) (fun j => form_one _) good).subset
  rintro t ⟨z,hz,hA,hM⟩
  obtain ⟨w, hw, eq, hwE⟩ := (he _).mp hA
  obtain ⟨a,ha,ha'⟩ := (projPt_eq_iff hw hz).mp eq
  refine ⟨w,hw,fun f hf => by simpa only [aeval_eq_eval] using hwE f hf,?_⟩
  intro j
  rw [eval_form,eval_form]
  simp only [ha', mul_left_comm _ a,← Finset.mul_sum,hM]

theorem support_union {n k : ℕ} (A B : Set (HSpace n))
    (ha : SmallSupport n k A) (hb : SmallSupport n k B) :
    SmallSupport n k (A ∪ B) := by
  obtain ⟨pa,L,hl⟩ := ha
  obtain ⟨pb,M,hm⟩ := hb
  have badA := finite_parameters A pa L M hl
  have badB := finite_parameters B pb M L hm
  obtain ⟨t,ht⟩ := ((badA.union (badB.image (fun z : ℂ => z⁻¹))).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_union,not_or] at ht
  refine ⟨projAlg_union pa pb,fun j i => M j i - t*L j i,?_⟩
  intro z hz h
  by_contra! hbad
  have hrel (j) : (∑ i, M j i * z i) = t * ∑ i, L j i * z i := by
    specialize hbad j
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at hbad
    exact sub_eq_zero.mp hbad
  rcases h with h|h
  · exact ht.2.1 ⟨z,hz,h,hrel⟩
  · refine ht.2.2 ⟨t⁻¹,⟨z,hz,h,fun j => ?_⟩, inv_inv _⟩
    rw [hrel, inv_mul_cancel_left₀ ht.1]

end HodgePencil

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2.H1 := fun _ _ => HodgePencil.support_union
