import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

/-!
A forest and a 2-degenerate graph admit orientations towards earlier vertices
in their respective orders with at most one and two outgoing arcs. Rank by
the second order. At most one outgoing arc per vertex fails to decrease rank.

It suffices to hit the closed outneighbourhoods of the saturated vertices
(outdegree three) with an independent set. Outside this set the outdegree
is at most two, and in every induced subgraph a minimum-rank vertex has
outdegree at most one. This forces 3-degeneracy and leaves four colours.
H2 isolates instances obstructing every such choice of lists and ranks.
-/
namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2
open OMA.S_opg_coloring_the_union_of_degenerate_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (out : V → Finset V) (r : V → ℕ),
    (∀ v w, G.Adj v w → w ∈ out v ∨ v ∈ out w) →
    (∀ v, (out v).card ≤ 3) →
    (∀ v, ((out v).filter fun w => r v ≤ r w).card ≤ 1) →
    ∀ I : Finset V, (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
    (∀ v, v ∉ I → (out v).card = 3 → ∃ w ∈ out v, w ∈ I) →
    G.Colorable 5

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    IsDegenerate F 1 → IsDegenerate D 2 →
    (∃ v, 3 ≤ (Finset.univ.filter (fun w => F.Adj v w)).card) →
    (∀ (out : V → Finset V) (r : V → ℕ),
      (∀ v w, (F ⊔ D).Adj v w → w ∈ out v ∨ v ∈ out w) →
      (∀ v, (out v).card ≤ 3) →
      (∀ v, ((out v).filter fun w => r v ≤ r w).card ≤ 1) →
      ∀ I : Finset V, (∀ v ∈ I, ∀ w ∈ I, ¬ (F ⊔ D).Adj v w) →
      ∃ v, v ∉ I ∧ (out v).card = 3 ∧ ∀ w ∈ out v, w ∉ I) →
    (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H2 := by
  intro good bad V _ _ F D _ _ hf hd hb
  by_contra hn
  apply hn
  refine bad V F D hf hd hb ?_
  intro out r cover cap rank I hind
  by_contra! h
  exact hn (good V (F ⊔ D) out r cover cap rank I hind h)

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2
