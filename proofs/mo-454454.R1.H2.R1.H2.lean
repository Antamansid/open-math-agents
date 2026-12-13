import OMAReductions.R_mo_454454_R1_H2_R1
import Mathlib

/-! Restrict to a block containing the residual support. At 2k+1 points
with (k+1)-transitivity there is a nonidentity generator supported on
at most k+1 points. Every conjugate of this generator is in the closure,
by matching the conjugator on that support. This gives the alternating
group on the block. The lifted word uses exactly the prescribed moves. -/
namespace BlockMoves
open OMA.S_mo_454454
open Equiv.Perm Finset

-- The embedding argument adapts the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17b5399e54d7b894746615057800dbe699806657/reductions/mo-454454.R1.lean
theorem agree {n m : ℕ} {S : Set (Perm n)} (le : m ≤ n) (tr : TupleTransitive m S)
    (p : Perm n) (D : Finset (Fin n)) (small : D.card ≤ m) :
    ∃ a ∈ S, ∀ x ∈ D, a x = p x := by
  obtain ⟨B,hDB,hB⟩ := Finset.exists_superset_card_eq small (by simpa using le)
  obtain ⟨u,hu⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin m) (by simpa using hB.symm)
  obtain ⟨a,ha,e⟩ := tr u (u.trans p.toEmbedding)
  refine ⟨a,ha,?_⟩
  intro x hx
  have b := hDB hx
  rw [← hu] at b
  obtain ⟨i,_,rfl⟩ := mem_map.mp b
  exact e i

theorem contains {k : ℕ} (big : 3 ≤ k) (S : Set (Perm (2*k+1)))
    (tr : TupleTransitive (k+1) S) :
    alternatingGroup (Fin (2*k+1)) ≤ Subgroup.closure S := by
  classical
  let x : Fin (2*k+1) := ⟨0,by omega⟩
  let y : Fin (2*k+1) := ⟨1,by omega⟩
  have ne : x ≠ y := by simp [x,y]
  obtain ⟨D,sub,dcard⟩ := exists_superset_card_eq
    (show ({x,y} : Finset (Fin (2*k+1))).card ≤ k+1 by rw [card_pair ne];omega)
    (by rw [Fintype.card_fin];omega)
  have xc : x ∈ D := sub (by simp)
  have yc : y ∈ D := sub (by simp)
  have le : k+1 ≤ 2*k+1 := by omega
  obtain ⟨g,hg,e⟩ := agree le tr (Equiv.swap x y) (insert x Dᶜ) (by
    apply (card_insert_le _ _).trans
    rw [card_compl,Fintype.card_fin,dcard];omega)
  have gne : g ≠ 1 := by
    intro h
    have := e x (by simp)
    rw [h,one_apply,Equiv.swap_apply_left] at this
    exact ne this
  have gs : g.support.card ≤ k+1 := by
    rw [← dcard]
    apply card_le_card
    intro z hz
    by_contra v
    have zx : z ≠ x := fun h => v (h ▸ xc)
    have zy : z ≠ y := fun h => v (h ▸ yc)
    exact (mem_support.mp hz) ((e z (by simp [v])).trans (Equiv.swap_apply_of_ne_of_ne zx zy))
  let N := Subgroup.normalClosure ({g} : Set (Perm (2*k+1)))
  have nt : Nontrivial N := (Subgroup.nontrivial_iff_exists_ne_one N).mpr
    ⟨g,Subgroup.subset_normalClosure (Set.mem_singleton g),gne⟩
  apply (alternatingGroup_le_of_normal (by rw [Nat.card_eq_fintype_card,Fintype.card_fin];omega) nt).trans
  apply (Subgroup.closure_le _).mpr
  intro z hz
  obtain ⟨a,ha,c⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  have ag : a = g := ha
  subst a
  obtain ⟨p,rfl⟩ := isConj_iff.mp c
  obtain ⟨b,hb,hb'⟩ := agree le tr p g.support gs
  have dis : (p⁻¹*b).Disjoint g := by
    apply disjoint_iff_eq_or_eq.mpr
    intro v
    by_cases h : v ∈ g.support
    · left; simp [hb' _ h]
    · exact .inr (notMem_support.mp h)
  have eq : p*g*p⁻¹ = b*g*b⁻¹ := by
    calc
      _ = p * (g*(p⁻¹*b)) * b⁻¹ := by group
      _ = p * ((p⁻¹*b)*g) * b⁻¹ := by rw [dis.commute.eq]
      _ = _ := by group
  rw [eq]
  exact (Subgroup.closure S).mul_mem
    ((Subgroup.closure S).mul_mem (Subgroup.subset_closure hb) (Subgroup.subset_closure hg))
    ((Subgroup.closure S).inv_mem (Subgroup.subset_closure hb))

theorem supported {n t : ℕ} (B : Finset (Fin n)) (f : Fin t ≃ B)
    (p : Perm n) (fix : ∀ x, x ∉ B → p x=x) :
    ∃ b : Perm t, extendDomainHom f b = p := by
  have move (x) (hx : p x ≠ x) : x ∈ B := Classical.byContradiction fun z => hx (fix x z)
  have st : ∀ x, p x ∈ B ↔ x ∈ B := by
    intro x
    by_cases h : p x=x
    · rw [h]
    · exact iff_of_true (move _ (p.injective.ne h)) (move _ h)
  let a := p.subtypePerm (p:=fun x => x ∈ B) st
  refine ⟨f.permCongr.symm a,?_⟩
  change ofSubtype (f.permCongr (f.permCongr.symm a))=p
  rw [Equiv.apply_symm_apply]
  exact ofSubtype_subtypePerm st move

theorem onBlock {n m k : ℕ} {S : Set (Perm n)} (eq : n=m+k)
    (tr : TupleTransitive m S) (B : Finset (Fin n)) (size : B.card=2*k+1)
    (f : Fin (2*k+1) ≃ B) :
    TupleTransitive (k+1) {p : Perm (2*k+1) | extendDomainHom f p ∈ S} := by
  intro u v
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair u v u.injective v.injective
  let a := u.trans (f.toEmbedding.trans (Function.Embedding.subtype (· ∈ B)))
  let C := Bᶜ ∪ univ.map a
  have small : C.card ≤ m := by
    apply (card_union_le _ _).trans
    have := card_le_univ B
    rw [Fintype.card_fin] at this
    rw [card_compl,Fintype.card_fin,card_map,card_univ,Fintype.card_fin]
    omega
  obtain ⟨b,hb,matchB⟩ := agree (by omega) tr (p.extendDomain f) C small
  have outside : ∀ x, x ∉ B → b x=x := by
    intro x hx
    rw [matchB _ (mem_union_left _ (mem_compl.mpr hx))]
    exact extendDomain_apply_not_subtype _ _ hx
  obtain ⟨q,hq⟩ := supported B f b outside
  refine ⟨q,show extendDomainHom f q ∈ S by rwa [hq],?_⟩
  intro i
  have h : (f (u i)).val ∈ C := mem_union_right _
    (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have w := matchB _ h
  rw [← hq,extendDomainHom_apply,extendDomain_apply_image,extendDomain_apply_image,hp] at w
  exact f.injective (Subtype.ext w)

theorem shrink (n m k : ℕ) (S : Set (Perm n)) (eq : n=m+k)
    (hk : 3 ≤ k) (nk : 2*k+1 ≤ n) (tr : TupleTransitive m S)
    (τ : Perm n) (sg : sign τ = 1) (sup : τ.support.card ≤ k+2) :
    ∃ (T : Set (Perm (2*k+1))) (ρ : Perm (2*k+1)),
        TupleTransitive (k+1) T ∧ ρ ∈ Subgroup.closure T ∧
        ∀ w : List (Perm (2*k+1)), (∀ b ∈ w, b ∈ T) → w.prod=ρ →
          ∃ v : List (Perm n), (∀ a ∈ v, a ∈ S) ∧ v.prod=τ ∧ v.length=w.length := by
  obtain ⟨B,hB,size⟩ := exists_superset_card_eq
    (show τ.support.card ≤ 2*k+1 by omega) (by rwa [Fintype.card_fin])
  let f : Fin (2*k+1) ≃ B := (equivFinOfCardEq size).symm
  let T := {p : Perm (2*k+1) | extendDomainHom f p ∈ S}
  have localT : TupleTransitive (k+1) T := onBlock eq tr B size f
  obtain ⟨ρ,e⟩ := supported B f τ (fun x hx => notMem_support.mp (fun h => hx (hB h)))
  have signρ : sign ρ = 1 := by rw [← sign_extendDomain ρ f,← extendDomainHom_apply,e,sg]
  refine ⟨T,ρ,localT,contains hk T localT (mem_alternatingGroup.mpr signρ),?_⟩
  intro w good prod
  refine ⟨w.map (extendDomainHom f),?_,by rw [← map_list_prod,prod,e],List.length_map _⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact good b hb

end BlockMoves

theorem OMA.solution : OMA.R_mo_454454_R1_H2_R1.H2 := by
  exact BlockMoves.shrink

