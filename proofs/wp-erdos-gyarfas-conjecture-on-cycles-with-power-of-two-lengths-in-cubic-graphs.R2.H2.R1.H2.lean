import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
import Mathlib

/-! Local restrictions on marked cores in the Erdős–Gyárfás descent. -/

namespace MarkedCore
open SimpleGraph Finset
open scoped Classical

theorem neighbors (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (hr : 2 ≤ G.degree r ∧ ∀ v, v ≠ r → 3 ≤ G.degree v)
    (minimal : ∀ U : Set V, U ≠ Set.univ → ∀ s : U,
      ¬ (2 ≤ (G.induce U).degree s ∧ ∀ v, v ≠ s → 3 ≤ (G.induce U).degree v)) :
    ∀ x : V, ∃ y, G.Adj x y ∧ G.degree y ≤ 3 := by
  classical
  intro x
  by_contra! h
  obtain ⟨U,hu⟩ : ∃ U : Set V, ∀ v, v ∈ U ↔ v ≠ x := ⟨{v | v ≠ x},fun _ => Iff.rfl⟩
  have proper : U ≠ Set.univ := fun he => (hu x).mp (by rw [he]; exact Set.mem_univ x) rfl
  have lower (v : U) (m : ℕ) (hm : m ≤ 3) (hd : m ≤ G.degree v) :
      m ≤ (G.induce U).degree v := by
    have hc : ((G.neighborFinset v.val).erase x).card ≤ (G.induce U).degree v := by
      rw [← card_neighborFinset_eq_degree]
      apply card_le_card_of_injOn (fun t => if he : t ≠ x then (⟨t,(hu t).mpr he⟩ : U) else v)
      · intro t ht
        obtain ⟨hne,had⟩ := mem_erase.mp ht
        simp only [Finset.mem_coe,dif_pos hne,mem_neighborFinset]
        exact (G.mem_neighborFinset v.val t).mp had
      · intro t ht w hw he
        simp only [dif_pos (mem_erase.mp ht).1,dif_pos (mem_erase.mp hw).1] at he
        exact congrArg Subtype.val he
    by_cases had : x ∈ G.neighborFinset v.val
    · have hdeg := h _ ((G.mem_neighborFinset _ _).mp had).symm
      have hh := card_erase_add_one had
      rw [card_neighborFinset_eq_degree] at hh
      omega
    · rw [erase_eq_of_notMem had,card_neighborFinset_eq_degree] at hc
      exact hd.trans hc
  by_cases hx : x = r
  · obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hx]; omega)
    let s : U := ⟨y,(hu y).mpr hy.ne.symm⟩
    have hv (v : U) := hr.2 v (by rw [← hx]; exact (hu v).mp v.property)
    exact minimal U proper s ⟨lower s 2 (by decide) (by have := hv s; omega),
      fun v _ => lower v 3 le_rfl (hv v)⟩
  · let s : U := ⟨r,(hu r).mpr (Ne.symm hx)⟩
    refine minimal U proper s ⟨lower s 2 (by decide) hr.1,fun v hv => lower v 3 le_rfl ?_⟩
    exact hr.2 _ (fun he => hv (Subtype.ext he))


theorem sparse (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (indep : ∀ x y, G.Adj x y → 4 ≤ G.degree x → G.degree y ≤ 3)
    (low : ∀ x : V, ∃ y, G.Adj x y ∧ G.degree y ≤ 3) :
    3 * (univ.filter (fun v => 4 ≤ G.degree v)).card ≤ Fintype.card V := by
  classical
  let H := univ.filter (fun v => 4 ≤ G.degree v)
  let L := univ.filter (fun v => ¬4 ≤ G.degree v)
  have hc : H.card+L.card = Fintype.card V :=
    (card_filter_add_card_filter_not (s := univ) (fun v => 4 ≤ G.degree v)).trans card_univ
  have hh (v : V) (hv : v ∈ H) : 4 ≤ (bipartiteAbove G.Adj L v).card := by
    have hg := (mem_filter.mp hv).2
    have ht : G.neighborFinset v ⊆ bipartiteAbove G.Adj L v := by
      intro w hw
      have ha := (G.mem_neighborFinset v w).mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by have := indep _ _ ha hg; omega⟩,ha⟩
    exact hg.trans (by simpa only [card_neighborFinset_eq_degree] using card_le_card ht)
  have hl (v : V) (hv : v ∈ L) : (bipartiteBelow G.Adj H v).card ≤ 2 := by
    have hg := (mem_filter.mp hv).2
    obtain ⟨w,hw,hd⟩ := low v
    have ht : bipartiteBelow G.Adj H v ⊆ (G.neighborFinset v).erase w := by
      intro t ht
      obtain ⟨hm,ha⟩ := mem_filter.mp ht
      refine mem_erase.mpr ⟨?_,(G.mem_neighborFinset v t).mpr (SimpleGraph.Adj.symm ha)⟩
      intro he
      subst t
      have := (mem_filter.mp hm).2
      omega
    have hk := card_erase_add_one ((G.mem_neighborFinset v w).mpr hw)
    rw [card_neighborFinset_eq_degree] at hk
    exact (card_le_card ht).trans (by omega)
  have hmain : H.card * 4 ≤ L.card * 2 := calc
    _ = ∑ _v ∈ H, 4 := by simp
    _ ≤ ∑ v ∈ H, (bipartiteAbove G.Adj L v).card := sum_le_sum hh
    _ = ∑ v ∈ L, (bipartiteBelow G.Adj H v).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ ≤ ∑ _v ∈ L, 2 := sum_le_sum hl
    _ = _ := by simp
  change 3*H.card ≤ _
  omega

end MarkedCore

theorem OMA.solution : OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1.H2 := by
  intro V _ G _ r hr minimal hi
  have low := MarkedCore.neighbors V G r hr minimal
  exact ⟨low,MarkedCore.sparse V G hi low⟩
