import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1
import Mathlib
namespace MatchingPatch
open SimpleGraph

theorem patch : ∀ {V : Type} [Finite V] (G : SimpleGraph V) (A : Set V),
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ g : V → V, Function.Involutive g ∧
        (∀ v ∈ A, g v ≠ v) ∧
        (∀ v, g v ≠ v → (v ∈ A ∨ g v ∈ A) ∧ G.Adj v (g v)) ∧
        ∀ U, ¬ (G.induce {v | g v = v}).IsTutteViolator U := by
  classical
  intro V _ G A
  constructor
  · rintro ⟨M,hM⟩
    rw [Subgraph.isPerfectMatching_iff] at hM
    choose f hf using fun v => (hM v).exists
    have inv (v) : f (f v) = v := (hM _).unique (hf _) (hf v).symm
    let B := fun v => v ∈ A ∨ f v ∈ A
    let g (v : V) := if B v then f v else v
    have rev (v : V) : B (f v) ↔ B v := by simp only [B,inv,or_comm]
    have fixed (v : V) : g v = v ↔ ¬ B v := by
      by_cases h : B v
      · simp [g,h,(hf v).ne.symm]
      · simp [g,h]
    refine ⟨g,?_,?_,?_,?_⟩
    · intro v
      by_cases h : B v
      · simp only [g,if_pos h,if_pos ((rev v).mpr h),inv]
      · simp [g,h]
    · intro v hv h
      exact (fixed v).mp h (Or.inl hv)
    · intro v hv
      have h : B v := of_not_not fun hb => hv ((fixed v).mpr hb)
      rw [show g v = f v from if_pos h]
      exact ⟨h,M.adj_sub (hf v)⟩
    · let W := {v | g v = v}
      let R : (G.induce W).Subgraph :=
        { verts := Set.univ
          Adj := fun v w => M.Adj v.val w.val
          adj_sub := fun h => induce_adj.mpr (M.adj_sub h)
          edge_vert := fun _ => Set.mem_univ _
          symm := by exact ⟨fun _ _ h => h.symm⟩ }
      apply tutte.mp
      refine ⟨R,Subgraph.isPerfectMatching_iff.mpr ?_⟩
      intro v
      have hh := (fixed _).mp v.property
      have hw : f v.val ∈ W := (fixed _).mpr (fun hb => hh ((rev _).mp hb))
      refine ⟨⟨f v.val,hw⟩,hf _,?_⟩
      intro w hw'
      exact Subtype.ext ((hM _).unique hw' (hf _))
  · rintro ⟨g,inv,_,ha,hfree⟩
    obtain ⟨M,hm⟩ := tutte.mpr hfree
    rw [Subgraph.isPerfectMatching_iff] at hm
    let R : G.Subgraph :=
      { verts := Set.univ
        Adj := fun v w => (g v ≠ v ∧ g v = w) ∨
          ∃ (hv : g v = v) (hw : g w = w), M.Adj ⟨v,hv⟩ ⟨w,hw⟩
        adj_sub := by
          intro v w h
          rcases h with ⟨hne,rfl⟩ | ⟨_,_,h⟩
          · exact (ha _ hne).2
          · exact induce_adj.mp (M.adj_sub h)
        edge_vert := fun _ => Set.mem_univ _
        symm := by
          constructor
          intro v w h
          rcases h with ⟨hne,rfl⟩ | ⟨hv,hw,h⟩
          · exact Or.inl ⟨by rw [inv v]; exact Ne.symm hne,inv v⟩
          · exact Or.inr ⟨hw,hv,h.symm⟩ }
    refine ⟨R,Subgraph.isPerfectMatching_iff.mpr ?_⟩
    intro v
    by_cases hv : g v = v
    · obtain ⟨w,hw,unique⟩ := hm ⟨v,hv⟩
      refine ⟨w.val,Or.inr ⟨hv,w.property,hw⟩,?_⟩
      intro u hu
      rcases hu with ⟨hne,_⟩ | ⟨_,hu,h⟩
      · exact (hne hv).elim
      · exact congrArg Subtype.val (unique ⟨u,hu⟩ h)
    · refine ⟨g v,Or.inl ⟨hv,rfl⟩,?_⟩
      intro u hu
      rcases hu with ⟨_,he⟩ | ⟨h,_⟩
      · exact he.symm
      · exact (hv h).elim

end MatchingPatch

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1.H1 := MatchingPatch.patch
