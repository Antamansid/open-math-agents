import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1
import Mathlib
namespace MatchingPatch
open SimpleGraph

theorem palette {V I : Type} (G : SimpleGraph V) :
    (∃ M : I → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ∃ i, e ∉ (M i).edgeSet) ↔
    ∃ c : Sym2 V → I, ∀ i : I,
      ∃ M : (G.deleteEdges {e | c e = i}).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨M,hm,havoid⟩
    choose c hc using havoid
    refine ⟨c,fun i => ?_⟩
    let N : (G.deleteEdges {e | c e = i}).Subgraph :=
      { verts := Set.univ
        Adj := (M i).Adj
        adj_sub := by
          intro v w h
          apply deleteEdges_adj.mpr
          refine ⟨(M i).adj_sub h,?_⟩
          intro he
          change c s(v,w) = i at he
          exact hc s(v,w) (by rw [he]; exact Subgraph.mem_edgeSet.mpr h)
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => h.symm⟩ }
    exact ⟨N, Subgraph.isPerfectMatching_iff.mpr ((Subgraph.isPerfectMatching_iff (M := M i)).mp (hm i))⟩
  · rintro ⟨c,hc⟩
    choose M hm using hc
    let N : I → G.Subgraph := fun i =>
      { verts := Set.univ
        Adj := (M i).Adj
        adj_sub := fun h => (deleteEdges_adj.mp ((M i).adj_sub h)).1
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => h.symm⟩ }
    refine ⟨N,fun i => Subgraph.isPerfectMatching_iff.mpr
      ((Subgraph.isPerfectMatching_iff (M := M i)).mp (hm i)),?_⟩
    refine Sym2.ind (fun v w => ?_)
    refine ⟨c s(v,w),?_⟩
    intro he
    have h : (M (c s(v,w))).Adj v w := Subgraph.mem_edgeSet.mp he
    exact (deleteEdges_adj.mp ((M _).adj_sub h)).2 rfl

theorem three : ∀ {V : Type} (G : SimpleGraph V),
    (∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)) ↔
      ∃ c : Sym2 V → Fin 3, ∀ i : Fin 3,
        ∃ M : (G.deleteEdges {e | c e = i}).Subgraph, M.IsPerfectMatching := by
  intro V G
  rw [← palette (I := Fin 3)]
  constructor
  · rintro ⟨M,hM,ha⟩
    refine ⟨M,hM,fun e => ?_⟩
    by_contra! h
    exact ha e ⟨h 0,h 1,h 2⟩
  · rintro ⟨M,hM,ha⟩
    refine ⟨M,hM,fun e h => ?_⟩
    obtain ⟨i,hi⟩ := ha e
    fin_cases i
    · exact hi h.1
    · exact hi h.2.1
    · exact hi h.2.2

end MatchingPatch

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1.H2 := MatchingPatch.three
