import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

/-!
Two triangles conflict when they share an edge. A subcubic conflict graph
admits a cover costing at most twice a packing. Thus the remaining graphs
need both a triangle with four conflicts and an edge in at least three triangles.
-/
namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2
open Finset SimpleGraph

/-- An abstract covering lemma for conflict graphs of maximum degree three. -/
def H1 : Prop := ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
    (R : α → α → Prop) [DecidableRel R] (H : α → β → Prop),
    (∀ x y, R x y → R y x) → (∀ x, ¬ R x x) →
    ∀ A : Finset α, (∀ x ∈ A, ∃ b, H x b) →
      (∀ x ∈ A, ∀ y ∈ A, R x y → ∃ b, H x b ∧ H y b) →
      (∀ x ∈ A, (A.filter (R x)).card ≤ 3) →
      ∃ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧
        ∃ B : Finset β, (∀ x ∈ A, ∃ b ∈ B, H x b) ∧ B.card ≤ 2*I.card

/-- At most one other triangle can meet a fixed triangle at each of its edges. -/
def H2 : Prop := ∀ (V : Type) [DecidableEq V] (A : Finset (Finset V)),
    (∀ x ∈ A, x.card = 3) →
    (∀ u v : V, u ≠ v → (A.filter (fun t => u ∈ t ∧ v ∈ t)).card ≤ 2) →
    ∀ x ∈ A, (A.filter (fun y => x ≠ y ∧ 1 < (x ∩ y).card)).card ≤ 3

/-- The remaining high-conflict graphs. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    (∃ A : Finset (Finset V), (∀ x ∈ A, G.IsNClique 3 x) ∧
      (∃ u v : V, u ≠ v ∧ 3 ≤ (A.filter (fun t => u ∈ t ∧ v ∈ t)).card) ∧
      (∃ x ∈ A, 4 ≤ (A.filter (fun y => x ≠ y ∧ 1 < (x ∩ y).card)).card)) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → H3 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H2 := by
  classical
  intro general books hard V _ _ G k hk upper _
  let A := univ.filter (fun x => G.IsNClique 3 x)
  have tri (x) (hx : x ∈ A) : G.IsNClique 3 x := (mem_filter.mp hx).2
  have three (x) (hx : x ∈ A) : x.card = 3 := (tri x hx).card_eq
  let R := fun x y : Finset V => x ≠ y ∧ 1 < (x ∩ y).card
  by_cases small : ∀ x ∈ A, (A.filter (R x)).card ≤ 3
  swap
  · have thick : ¬ ∀ u v : V, u ≠ v → (A.filter (fun t => u ∈ t ∧ v ∈ t)).card ≤ 2 :=
      fun h => small (books V A three h)
    push Not at small thick
    exact hard V G k hk upper ⟨A,tri,thick,small⟩
  let H := fun (x : Finset V) (e : Sym2 V) => ∃ a ∈ x, ∃ b ∈ x, a ≠ b ∧ e=s(a,b)
  have single (x) (hx : x ∈ A) : ∃ e, H x e := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < x.card by rw [three _ hx];decide)
    exact ⟨s(a,b),a,ha,b,hb,ne,rfl⟩
  have both (x) (_ : x ∈ A) (y) (_ : y ∈ A) (h : R x y) : ∃ e, H x e ∧ H y e := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h.2
    exact ⟨s(a,b),⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,ne,rfl⟩,
      ⟨a,(mem_inter.mp ha).2,b,(mem_inter.mp hb).2,ne,rfl⟩⟩
  have sym (x y) (h : R x y) : R y x := ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
  obtain ⟨I,sub,indep,B,hit,cost⟩ := general _ _ R H sym (fun x h => h.1 rfl) A single both small
  have hI := upper I (fun t ht => tri _ (sub ht))
    (fun t ht u hu ne => le_of_not_gt fun h => indep t ht u hu ⟨ne,h⟩)
  refine ⟨B,by omega,?_⟩
  intro t ht
  have mem : t ∈ A := mem_filter.mpr ⟨mem_univ _,ht.mono (G.deleteEdges_le _)⟩
  obtain ⟨e,he,a,ha,b,hb,ne,rfl⟩ := hit t mem
  exact (deleteEdges_adj.mp (ht.isClique ha hb ne)).2 he

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2
