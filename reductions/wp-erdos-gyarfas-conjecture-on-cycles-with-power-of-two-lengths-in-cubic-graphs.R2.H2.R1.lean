import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2
import Mathlib

/-! Descend in the number of vertices, then edges. In an induced-minimal
marked core every vertex has a neighbour of degree at most three. By edge
minimality the high vertices form an independent set. Counting edges between
the two classes leaves at most one third of the vertices of degree above three.
The marked vertex, if of degree two, is counted in the low class. -/

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
open SimpleGraph Finset
open scoped Classical

/-- Thin an edge joining high vertices without losing the degree conditions. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) →
    ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y →
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧ H.edgeFinset.card < G.edgeFinset.card ∧
      2 ≤ H.degree r ∧ ∀ v, v ≠ r → 3 ≤ H.degree v

/-- Local and global degree restrictions forced by minimality. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) →
    (∀ U : Set V, U ≠ Set.univ → ∀ s : U,
      ¬ (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v)) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → G.degree y ≤ 3) →
    (∀ x : V, ∃ y, G.Adj x y ∧ G.degree y ≤ 3) ∧
    3 * (univ.filter (fun v => 4 ≤ G.degree v)).card ≤ Fintype.card V

/-- The remaining case consists of sparse marked cores with no smaller
induced marked subgraph, even after choosing a different mark. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) →
    (∀ U : Set V, U ≠ Set.univ → ∀ s : U,
      ¬ (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v)) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → G.degree y ≤ 3) →
    (∀ x : V, ∃ y, G.Adj x y ∧ G.degree y ≤ 3) →
    3 * (univ.filter (fun v => 4 ≤ G.degree v)).card ≤ Fintype.card V →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.H2 := by
  classical
  intro trim structureBound sparseCase V _ G _ r hr _
  suffices all : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) →
      Fintype.card V = n → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k from all _ V G r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices edges : ∀ b : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V),
    (2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v) →
        Fintype.card V = n → G.edgeFinset.card = b → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2^k by
      intro W _ F _ t ht size
      exact edges _ W F t ht size rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b jh =>
      intro V _ G _ r hr size weight
      by_cases small : ∃ U : Set V, U ≠ Set.univ ∧ ∃ s : U,
          2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v
      · obtain ⟨U,proper,s,hs⟩ := small
        obtain ⟨v,hv⟩ : ∃ v, v ∉ U := by
          by_contra! h
          exact proper (Set.eq_univ_of_forall h)
        have hcard : Fintype.card U < n := size ▸ Fintype.card_subtype_lt hv
        exact OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2.lift_cycle (ih _ hcard U (G.induce U) s hs rfl)
      have minimal : ∀ U : Set V, U ≠ Set.univ → ∀ s : U,
          ¬ (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v) := by
        intro U hU s hs
        exact small ⟨U,hU,s,hs⟩
      by_cases hi : ∀ x y, G.Adj x y → 4 ≤ G.degree x → G.degree y ≤ 3
      · obtain ⟨hl,hd⟩ := structureBound V G r hr minimal hi
        exact sparseCase V G r hr minimal hi hl hd
      push Not at hi
      obtain ⟨x,y,hxy,hx,hy⟩ := hi
      obtain ⟨H,decH,hsub,he,hdeg⟩ := trim V G r hr x y hxy hx hy
      obtain ⟨v,c,hc,k,hk⟩ := jh _ (he.trans_eq weight) V H r hdeg size rfl
      let f := SimpleGraph.Hom.ofLE hsub
      exact ⟨f v,c.map f,hc.map (show Function.Injective f from fun _ _ h => h),k,by simpa using hk⟩

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
