import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
import Mathlib

/-! Local restrictions on marked cores in the Erdős–Gyárfás descent. -/

namespace MarkedCore
open SimpleGraph Finset
open scoped Classical

theorem trim (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hr : 2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v)
    (x y : V) (hxy : G.Adj x y) (hx : 4 ≤ G.degree x) (hy : 4 ≤ G.degree y) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧ H.edgeFinset.card < G.edgeFinset.card ∧
      2 ≤ H.degree r ∧ ∀ v, v ≠ r → 3 ≤ H.degree v := by
  classical
  let H := G.deleteEdges {s(x,y)}
  have sub : H ≤ G := deleteEdges_le _
  have smaller : H.edgeFinset.card < G.edgeFinset.card := by
    apply card_lt_card
    refine ⟨edgeFinset_mono sub,fun h => ?_⟩
    have hm : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr hxy
    have hd : H.Adj x y := mem_edgeFinset.mp (h hm)
    exact (deleteEdges_adj.mp hd).2 (Set.mem_singleton _)
  have loss (v w : V) (hvw : G.Adj v w)
      (k : ∀ t, s(v,t) = s(x,y) → t = w) : G.degree v ≤ H.degree v + 1 := by
    have hm := (G.mem_neighborFinset v w).mpr hvw
    have ht : (G.neighborFinset v).erase w ⊆ H.neighborFinset v := by
      intro t ht
      obtain ⟨hne,had⟩ := mem_erase.mp ht
      exact (H.mem_neighborFinset v t).mpr
        (deleteEdges_adj.mpr ⟨(G.mem_neighborFinset v t).mp had,fun he => hne (k t he)⟩)
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,← card_erase_add_one hm]
    exact Nat.add_le_add_right (card_le_card ht) _
  have keep (v : V) (m : ℕ) (hm : m ≤ 3) (hd : m ≤ G.degree v) : m ≤ H.degree v := by
    by_cases h : v = x
    · subst v
      have := loss x y hxy (fun t he => by rcases Sym2.eq_iff.mp he with h|h <;> grind)
      omega
    by_cases h' : v = y
    · subst v
      have := loss y x hxy.symm (fun t he => by rcases Sym2.eq_iff.mp he with h|h <;> grind)
      omega
    have ht : G.neighborFinset v ⊆ H.neighborFinset v := by
      intro t ht
      apply (H.mem_neighborFinset v t).mpr
      refine deleteEdges_adj.mpr ⟨(G.mem_neighborFinset v t).mp ht,fun he => ?_⟩
      rcases Sym2.eq_iff.mp he with h₁|h₂
      · exact h h₁.1
      · exact h' h₂.1
    exact hd.trans (by simpa only [card_neighborFinset_eq_degree] using card_le_card ht)
  exact ⟨H,inferInstance,sub,smaller,keep r 2 (by decide) hr.1,
    fun v hv => keep v 3 le_rfl (hr.2 v hv)⟩

end MarkedCore

theorem OMA.solution : OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1.H1 := MarkedCore.trim
