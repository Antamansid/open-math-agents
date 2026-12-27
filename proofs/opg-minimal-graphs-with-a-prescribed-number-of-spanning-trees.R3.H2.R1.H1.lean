import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1
import Mathlib

/-! Transfer on composite arguments, keeping the cofactor composite at every removal. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H1.lean (via LTS Wiki)

-- Step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H1: hypothesis H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Credit: @YevhenDiachenko0

/-!
# Minimal graphs with a prescribed number of spanning trees, step H1

`α (d * q) ≤ α d + α q` for `d, q ≥ 3`.

Take a graph `G₁` on `α d` vertices with exactly `d` spanning trees and a graph `G₂` on `α q`
vertices with exactly `q` spanning trees, and join them by one bridge edge. Every spanning tree
of the join contains the bridge and restricts to a spanning tree on each side, and conversely,
so the join has exactly `d * q` spanning trees on `α d + α q` vertices.

Both minima are attained because the cycle `C_n` (`n ≥ 3`) has exactly `n` spanning trees: its
edge set minus any one edge (every edge lies on the Eulerian cycle, so it is not a bridge).

Edge counts do the bookkeeping: a graph on finitely many vertices is a tree iff it is connected
with one edge fewer than vertices, and an acyclic graph extends to a spanning tree of the
complete graph, so it has at most that many edges and is a tree when equality holds.
-/

namespace OMA.K1_opg_mgst_H1

open SimpleGraph

variable {V W : Type*}

/-- The edge sets of spanning trees of `G` (the set counted by `numSpanningTrees`). -/
def ST (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {T | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree}

theorem es_from {G : SimpleGraph V} {T : Set (Sym2 V)} (h : T ⊆ G.edgeSet) :
    (fromEdgeSet T).edgeSet = T := by
  ext e
  simp only [edgeSet_fromEdgeSet, Set.mem_diff]
  exact ⟨fun h' => h'.1, fun he => ⟨he, fun hd => G.not_isDiag_of_mem_edgeSet (h he) hd⟩⟩

theorem tree_iff_card [Finite V] {G : SimpleGraph V} {T : Set (Sym2 V)} (h : T ⊆ G.edgeSet) :
    (fromEdgeSet T).IsTree ↔ (fromEdgeSet T).Connected ∧ T.ncard + 1 = Nat.card V := by
  rw [isTree_iff_connected_and_card, es_from h, Nat.card_coe_set_eq]

theorem exists_tree_ge [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic) :
    ∃ F : SimpleGraph V, H ≤ F ∧ F.IsTree := by
  obtain ⟨F, h1, -, h3⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
  exact ⟨F, h1, h3⟩

theorem acyc_card_le [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic) :
    H.edgeSet.ncard + 1 ≤ Nat.card V := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨F, hle, hF⟩ := exists_tree_ge h
  have h2 := (isTree_iff_connected_and_card.mp hF).2
  rw [Nat.card_coe_set_eq] at h2
  have : H.edgeSet.ncard ≤ F.edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr hle) (Set.toFinite _)
  omega

theorem tree_of_acyc_card [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic)
    (hc : H.edgeSet.ncard + 1 = Nat.card V) : H.IsTree := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨F, hle, hF⟩ := exists_tree_ge h
  have h2 := (isTree_iff_connected_and_card.mp hF).2
  rw [Nat.card_coe_set_eq] at h2
  have hsub : H.edgeSet ⊆ F.edgeSet := edgeSet_subset_edgeSet.mpr hle
  have heq : H.edgeSet = F.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have : H = F := edgeSet_inj.mp heq
  exact this ▸ hF

theorem fromEdgeSet_map_adj {f : V → W} (hf : Function.Injective f) (T : Set (Sym2 V))
    (a b : V) : (fromEdgeSet (Sym2.map f '' T)).Adj (f a) (f b) ↔ (fromEdgeSet T).Adj a b := by
  simp only [fromEdgeSet_adj, hf.ne_iff]
  rw [← Sym2.map_pair_eq, (Sym2.map.injective hf).mem_set_image]

/-- Isomorphic graphs have the same number of spanning trees (one inequality). -/
theorem st_le_of_iso [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    (ST G).ncard ≤ (ST G').ncard := by
  classical
  haveI := Fintype.ofFinite W
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine Set.ncard_le_ncard_of_injOn (fun T => Sym2.map φ '' T) ?_ ?_ (Set.toFinite _)
  · rintro T ⟨hT, htree⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (Iso.map_mem_edgeSet_iff φ).mpr (hT he)
    · let ψ : fromEdgeSet T ≃g fromEdgeSet (Sym2.map φ '' T) :=
        { toEquiv := φ.toEquiv
          map_rel_iff' := fun {a b} => fromEdgeSet_map_adj φ.injective T a b }
      exact ψ.isTree_iff.mp htree
  · intro T _ T' _ h
    exact (Set.image_injective.mpr hinj) h

section join

variable (x0 : V) (y0 : W)

/-- The edge set obtained from edge sets on both sides plus the bridge. -/
def Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) : Set (Sym2 (V ⊕ W)) :=
  Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2 ∪ {s(Sum.inl x0, Sum.inr y0)}

theorem inl_ne_inr (e : Sym2 V) (e' : Sym2 W) :
    Sym2.map (Sum.inl : V → V ⊕ W) e ≠ Sym2.map Sum.inr e' := by
  induction e using Sym2.ind with
  | h a b =>
    induction e' using Sym2.ind with
    | h c d => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem inl_ne_br (e : Sym2 V) :
    Sym2.map (Sum.inl : V → V ⊕ W) e ≠ s(Sum.inl x0, Sum.inr y0) := by
  induction e using Sym2.ind with
  | h a b => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem inr_ne_br (e : Sym2 W) :
    Sym2.map (Sum.inr : W → V ⊕ W) e ≠ s(Sum.inl x0, Sum.inr y0) := by
  induction e using Sym2.ind with
  | h a b => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem pre_inl_Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Sym2.map Sum.inl ⁻¹' Phi x0 y0 T1 T2 = T1 := by
  ext e
  simp only [Phi, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
    (Sym2.map.injective Sum.inl_injective).mem_set_image]
  constructor
  · rintro ((h | ⟨e', _, h⟩) | h)
    · exact h
    · exact absurd h.symm (inl_ne_inr e e')
    · exact absurd h (inl_ne_br x0 y0 e)
  · intro h
    exact Or.inl (Or.inl h)

theorem pre_inr_Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Sym2.map Sum.inr ⁻¹' Phi x0 y0 T1 T2 = T2 := by
  ext e
  simp only [Phi, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
    (Sym2.map.injective Sum.inr_injective).mem_set_image]
  constructor
  · rintro ((⟨e', _, h⟩ | h) | h)
    · exact absurd h (inl_ne_inr e' e)
    · exact h
    · exact absurd h (inr_ne_br x0 y0 e)
  · intro h
    exact Or.inl (Or.inr h)

theorem disj12 (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Disjoint (Sym2.map Sum.inl '' T1) (Sym2.map Sum.inr '' T2) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, _, rfl⟩ ⟨e', _, h⟩
  exact inl_ne_inr e e' h.symm

theorem disj3 (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Disjoint (Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2) {s(Sum.inl x0, Sum.inr y0)} := by
  rw [Set.disjoint_singleton_right]
  rintro (⟨e, _, h⟩ | ⟨e, _, h⟩)
  · exact inl_ne_br x0 y0 e h
  · exact inr_ne_br x0 y0 e h

theorem Phi_ncard [Finite V] [Finite W] (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    (Phi x0 y0 T1 T2).ncard = T1.ncard + T2.ncard + 1 := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  rw [Phi, Set.ncard_union_eq (disj3 x0 y0 T1 T2) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (disj12 T1 T2) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective), Set.ncard_singleton]

variable {G1 : SimpleGraph V} {G2 : SimpleGraph W}

theorem Phi_sub {T1 : Set (Sym2 V)} {T2 : Set (Sym2 W)} (h1 : T1 ⊆ G1.edgeSet)
    (h2 : T2 ⊆ G2.edgeSet) :
    Phi x0 y0 T1 T2 ⊆ ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0)).edgeSet := by
  rintro e ((⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | h)
  · have := h1 he1
    induction e1 using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at this
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj]
      exact Or.inl (sum_adj_inl.mpr this)
  · have := h2 he2
    induction e2 using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at this
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj]
      exact Or.inl (sum_adj_inr.mpr this)
  · rw [Set.mem_singleton_iff] at h
    subst h
    rw [mem_edgeSet, sup_adj, edge_adj]
    simp

theorem Phi_mem [Finite V] [Finite W] {T1 : Set (Sym2 V)} {T2 : Set (Sym2 W)}
    (h1 : T1 ∈ ST G1) (h2 : T2 ∈ ST G2) :
    Phi x0 y0 T1 T2 ∈ ST ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0)) := by
  obtain ⟨hs1, ht1⟩ := h1
  obtain ⟨hs2, ht2⟩ := h2
  have hsub := Phi_sub x0 y0 hs1 hs2
  refine ⟨hsub, ?_⟩
  rw [tree_iff_card hsub]
  obtain ⟨hc1, hn1⟩ := (tree_iff_card hs1).mp ht1
  obtain ⟨hc2, hn2⟩ := (tree_iff_card hs2).mp ht2
  refine ⟨?_, ?_⟩
  · have hc := Connected.sum_sup_edge hc1 hc2 (v := x0) (w := y0)
    refine hc.mono ?_
    intro u v huv
    rw [sup_adj] at huv
    rcases huv with h | h
    · rcases u with a | a <;> rcases v with b | b
      · have h' := (fromEdgeSet_map_adj (Sum.inl_injective (β := W)) T1 a b).mpr (sum_adj_inl.mp h)
        exact fromEdgeSet_mono (Set.subset_union_left.trans Set.subset_union_left) h'
      · simp at h
      · simp at h
      · have h' := (fromEdgeSet_map_adj (Sum.inr_injective (α := V)) T2 a b).mpr (sum_adj_inr.mp h)
        exact fromEdgeSet_mono (Set.subset_union_right.trans Set.subset_union_left) h'
    · rw [edge_adj] at h
      obtain ⟨h | h, hne⟩ := h
      · obtain ⟨rfl, rfl⟩ := h
        rw [fromEdgeSet_adj]
        exact ⟨Or.inr rfl, hne⟩
      · obtain ⟨rfl, rfl⟩ := h
        rw [fromEdgeSet_adj]
        exact ⟨Or.inr Sym2.eq_swap, hne⟩
  · rw [Phi_ncard, Nat.card_sum]
    omega

/-- Every spanning tree of the join contains the bridge and splits into spanning trees. -/
theorem decomp [Finite V] [Finite W] {T : Set (Sym2 (V ⊕ W))}
    (hT : T ∈ ST ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0))) :
    Sym2.map Sum.inl ⁻¹' T ∈ ST G1 ∧ Sym2.map Sum.inr ⁻¹' T ∈ ST G2 ∧
      T = Phi x0 y0 (Sym2.map Sum.inl ⁻¹' T) (Sym2.map Sum.inr ⁻¹' T) := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  haveI : Nonempty V := ⟨x0⟩
  haveI : Nonempty W := ⟨y0⟩
  obtain ⟨hs, htree⟩ := hT
  set T1 := Sym2.map Sum.inl ⁻¹' T with hT1def
  set T2 := Sym2.map Sum.inr ⁻¹' T with hT2def
  have hcover : T ⊆ Phi x0 y0 T1 T2 := by
    intro e he
    have hK := hs he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet, sup_adj] at hK
      rcases u with a | a <;> rcases v with c | c
      · left; left
        refine ⟨s(a, c), ?_, Sym2.map_pair_eq _ _ _⟩
        show Sym2.map Sum.inl s(a, c) ∈ T
        rw [Sym2.map_pair_eq]
        exact he
      · right
        rcases hK with h | h
        · simp at h
        · rw [edge_adj] at h
          obtain ⟨h | h, -⟩ := h
          · obtain ⟨h1, h2⟩ := h
            rw [h1, h2]
            exact Set.mem_singleton _
          · simp at h
      · right
        rcases hK with h | h
        · simp at h
        · rw [edge_adj] at h
          obtain ⟨h | h, -⟩ := h
          · simp at h
          · obtain ⟨h1, h2⟩ := h
            rw [h1, h2, Set.mem_singleton_iff]
            exact Sym2.eq_swap
      · left; right
        refine ⟨s(a, c), ?_, Sym2.map_pair_eq _ _ _⟩
        show Sym2.map Sum.inr s(a, c) ∈ T
        rw [Sym2.map_pair_eq]
        exact he
  have hs1 : T1 ⊆ G1.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a c =>
      have hK := hs (show Sym2.map Sum.inl s(a, c) ∈ T from he)
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj] at hK
      rw [mem_edgeSet]
      rcases hK with h | h
      · exact sum_adj_inl.mp h
      · rw [edge_adj] at h
        simp at h
  have hs2 : T2 ⊆ G2.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a c =>
      have hK := hs (show Sym2.map Sum.inr s(a, c) ∈ T from he)
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj] at hK
      rw [mem_edgeSet]
      rcases hK with h | h
      · exact sum_adj_inr.mp h
      · rw [edge_adj] at h
        simp at h
  have hac1 : (fromEdgeSet T1).IsAcyclic := by
    let f : fromEdgeSet T1 →g fromEdgeSet T :=
      { toFun := Sum.inl
        map_rel' := fun {a c} h => by
          rw [fromEdgeSet_adj] at h ⊢
          refine ⟨?_, fun h' => h.2 (Sum.inl_injective h')⟩
          have : Sym2.map Sum.inl s(a, c) ∈ T := h.1
          rw [Sym2.map_pair_eq] at this
          exact this }
    exact htree.IsAcyclic.comap f Sum.inl_injective
  have hac2 : (fromEdgeSet T2).IsAcyclic := by
    let f : fromEdgeSet T2 →g fromEdgeSet T :=
      { toFun := Sum.inr
        map_rel' := fun {a c} h => by
          rw [fromEdgeSet_adj] at h ⊢
          refine ⟨?_, fun h' => h.2 (Sum.inr_injective h')⟩
          have : Sym2.map Sum.inr s(a, c) ∈ T := h.1
          rw [Sym2.map_pair_eq] at this
          exact this }
    exact htree.IsAcyclic.comap f Sum.inr_injective
  have hTc : T.ncard + 1 = Nat.card V + Nat.card W := by
    have := ((tree_iff_card hs).mp htree).2
    rwa [Nat.card_sum] at this
  have h1 : T1.ncard + 1 ≤ Nat.card V := by
    have := acyc_card_le hac1
    rwa [es_from hs1] at this
  have h2 : T2.ncard + 1 ≤ Nat.card W := by
    have := acyc_card_le hac2
    rwa [es_from hs2] at this
  have hb : s(Sum.inl x0, Sum.inr y0) ∈ T := by
    by_contra hb
    have hsub : T ⊆ Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2 := by
      intro e he
      rcases hcover he with h | h
      · exact h
      · rw [Set.mem_singleton_iff] at h
        exact absurd (h ▸ he) hb
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (disj12 T1 T2) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)] at this
    omega
  have hle := Set.ncard_le_ncard hcover (Set.toFinite _)
  rw [Phi_ncard] at hle
  refine ⟨⟨hs1, tree_of_acyc_card hac1 ?_⟩, ⟨hs2, tree_of_acyc_card hac2 ?_⟩, ?_⟩
  · rw [es_from hs1]
    omega
  · rw [es_from hs2]
    omega
  · refine Set.Subset.antisymm hcover ?_
    rintro e ((⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | h)
    · exact he1
    · exact he2
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact hb

/-- The spanning-tree count of a bridge join is the product of the counts. -/
theorem st_join [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    (ST ((A ⊕g B) ⊔ edge (Sum.inl x0) (Sum.inr y0))).ncard = (ST A).ncard * (ST B).ncard := by
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun p _ => Phi x0 y0 p.1 p.2) ?_ ?_ ?_
  · rintro ⟨T1, T2⟩ ⟨h1, h2⟩
    exact Phi_mem x0 y0 h1 h2
  · rintro ⟨T1, T2⟩ ⟨T1', T2'⟩ _ _ h
    simp only at h
    have e1 := congrArg (fun S => Sym2.map Sum.inl ⁻¹' S) h
    have e2 := congrArg (fun S => Sym2.map Sum.inr ⁻¹' S) h
    simp only [pre_inl_Phi, pre_inr_Phi] at e1 e2
    rw [e1, e2]
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := decomp x0 y0 hT
    exact ⟨(_, _), ⟨h1, h2⟩, h3.symm⟩

end join

/-- The cycle `C_(m+3)` has exactly `m + 3` spanning trees. -/
theorem st_cycle (m : ℕ) : (ST (cycleGraph (m + 3))).ncard = m + 3 := by
  have hE : (cycleGraph (m + 3)).edgeSet.ncard = m + 3 := by
    have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hall : ∀ e ∈ (cycleGraph (m + 3)).edgeSet, e ∈ (cycleGraph.cycle m).edges := by
    have hnd : (cycleGraph.cycle m).edges.Nodup := cycleGraph.isCycle_cycle.edges_nodup
    have hsub : (cycleGraph.cycle m).edges.toFinset ⊆ (cycleGraph (m + 3)).edgeFinset := by
      intro e he
      rw [mem_edgeFinset]
      exact (cycleGraph.cycle m).edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hcard : (cycleGraph.cycle m).edges.toFinset.card = m + 3 := by
      rw [List.toFinset_card_of_nodup hnd, Walk.length_edges, cycleGraph.length_cycle]
    have hEc : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, hE]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro e he
    have : e ∈ (cycleGraph (m + 3)).edgeFinset := mem_edgeFinset.mpr he
    rw [← heq] at this
    exact List.mem_toFinset.mp this
  have hconn : ∀ e ∈ (cycleGraph (m + 3)).edgeSet, ((cycleGraph (m + 3)).deleteEdges {e}).Connected := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hc : (cycleGraph (m + 3)).Connected := cycleGraph_connected
      refine hc.connected_delete_edge_of_not_isBridge ?_
      rw [isBridge_iff_forall_cycle_notMem he]
      intro hb
      exact hb (cycleGraph.cycle m) cycleGraph.isCycle_cycle (hall _ he)
  have hmem : ∀ T, T ∈ ST (cycleGraph (m + 3)) ↔ ∃ e ∈ (cycleGraph (m + 3)).edgeSet, T = (cycleGraph (m + 3)).edgeSet \ {e} := by
    intro T
    constructor
    · rintro ⟨hT, htree⟩
      have hc := ((tree_iff_card hT).mp htree).2
      rw [Nat.card_fin] at hc
      have hd : ((cycleGraph (m + 3)).edgeSet \ T).ncard = 1 := by
        rw [Set.ncard_sdiff hT (Set.toFinite _), hE]
        omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hd
      have heE : e ∈ (cycleGraph (m + 3)).edgeSet \ T := by
        rw [he]
        exact Set.mem_singleton e
      refine ⟨e, heE.1, ?_⟩
      rw [← he, Set.diff_diff_cancel_left hT]
    · rintro ⟨e, he, rfl⟩
      refine ⟨Set.diff_subset, ?_⟩
      rw [tree_iff_card Set.diff_subset]
      refine ⟨?_, ?_⟩
      · have : fromEdgeSet ((cycleGraph (m + 3)).edgeSet \ {e}) = (cycleGraph (m + 3)).deleteEdges {e} := by
          apply edgeSet_injective
          rw [es_from Set.diff_subset, edgeSet_deleteEdges]
        rw [this]
        exact hconn e he
      · rw [Set.ncard_sdiff_singleton_of_mem he, hE, Nat.card_fin]
        omega
  have hset : ST (cycleGraph (m + 3)) = (fun e => (cycleGraph (m + 3)).edgeSet \ {e}) '' (cycleGraph (m + 3)).edgeSet := by
    ext T
    rw [hmem]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
  rw [hset, Set.ncard_image_of_injOn, hE]
  intro e he e' he' h
  simp only at h
  by_contra hne
  have : e' ∈ (cycleGraph (m + 3)).edgeSet \ {e} := ⟨he', fun h' => hne (Set.mem_singleton_iff.mp h').symm⟩
  rw [h] at this
  exact this.2 rfl

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

theorem nonempty_S (n : ℕ) (hn : 3 ≤ n) :
    {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = n}.Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨m + 3, cycleGraph (m + 3), st_cycle m⟩

theorem pos_of_st {k : ℕ} (G : SimpleGraph (Fin k)) (h : (ST G).ncard ≠ 0) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    apply h
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext T
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, ht⟩
    exact ht.isConnected.nonempty.elim fun x => x.elim0
  · exact hk

end OMA.K1_opg_mgst_H1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees OMA.K1_opg_mgst_H1
  SimpleGraph in
private theorem joinTrees : ∀ d q : ℕ, 3 ≤ d → 3 ≤ q → α (d*q) ≤ α d + α q := by
  intro d q hd hq
  have hα : ∀ n, 3 ≤ n → ∃ G : SimpleGraph (Fin (α n)), (ST G).ncard = n :=
    fun n hn => Nat.sInf_mem (nonempty_S n hn)
  obtain ⟨G1, h1⟩ := hα d hd
  obtain ⟨G2, h2⟩ := hα q hq
  have ha : 0 < α d := pos_of_st G1 (by omega)
  have hb : 0 < α q := pos_of_st G2 (by omega)
  have hK : (ST ((G1 ⊕g G2) ⊔ edge (Sum.inl (⟨0, ha⟩ : Fin (α d)))
      (Sum.inr (⟨0, hb⟩ : Fin (α q))))).ncard = d * q := by
    rw [st_join, h1, h2]
  have φ := Iso.map (finSumFinEquiv (m := α d) (n := α q))
    ((G1 ⊕g G2) ⊔ edge (Sum.inl (⟨0, ha⟩ : Fin (α d))) (Sum.inr (⟨0, hb⟩ : Fin (α q))))
  have hK' := (le_antisymm (st_le_of_iso φ.symm) (st_le_of_iso φ)).trans hK
  show sInf {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = d * q} ≤ α d + α q
  exact Nat.sInf_le ⟨_, hK'⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.lean (via LTS Wiki)
-- Credit: @erubboli

/-!
Cayley's formula for the complete graph on `Fin k`.

Proof: a spanning tree is encoded by its parent map towards the root (each non-root vertex points
to a neighbour strictly closer to the root). Parent maps are counted through rooted forest maps
(non-root vertices `U` pointing into `U ∪ R`, with a strictly decreasing rank), using the
first-layer recursion `F(U, R) = ∑_{A ⊆ U} |R| ^ |A| F(U - A, A)` and the binomial theorem,
giving `F(U, R) = |R| (|U| + |R|) ^ (|U| - 1)`.
-/

namespace OMA.CayleyH2Aux

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def Fo (U R : Finset α) : Finset (α → α) := by
  classical
  exact Finset.univ.filter (fun f => (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
    ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x)

theorem mem_Fo {U R : Finset α} {f : α → α} : f ∈ Fo U R ↔
    (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
      ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x := by
  unfold Fo; simp

noncomputable def Pm (A R : Finset α) : Finset (α → α) := by
  classical
  exact Finset.univ.filter (fun h => (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R)

theorem mem_Pm {A R : Finset α} {h : α → α} : h ∈ Pm A R ↔
    (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R := by
  unfold Pm; simp

theorem card_Pm (A R : Finset α) : (Pm A R).card = R.card ^ A.card := by
  rw [← Finset.prod_const, ← Finset.card_pi]
  apply Finset.card_nbij' (fun h a _ => h a) (fun p x => if hx : x ∈ A then p x hx else x)
  · intro h hh
    rw [Finset.mem_coe, mem_Pm] at hh
    rw [Finset.mem_coe, Finset.mem_pi]
    intro a ha
    exact hh.2 a ha
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_pi] at hp
    rw [Finset.mem_coe, mem_Pm]
    refine ⟨fun x hx => by simp [hx], fun x hx => by simp [hx, hp x hx]⟩
  · intro h hh
    rw [Finset.mem_coe, mem_Pm] at hh
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hh.1 x hx]
  · intro p _
    funext a ha
    simp [ha]

theorem exists_root {U R : Finset α} {f : α → α} (hf : f ∈ Fo U R) (hU : U.Nonempty) :
    ∃ x ∈ U, f x ∈ R := by
  rw [mem_Fo] at hf
  obtain ⟨_, hmap, ρ, hρ⟩ := hf
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image U ρ hU
  refine ⟨x, hx, ?_⟩
  rcases Finset.mem_union.mp (hmap x hx) with h | h
  · exact absurd (hmin _ h) (not_le.mpr (hρ x hx))
  · exact h

theorem card_fiber {U R A : Finset α} (hUR : Disjoint U R) (hA : A ⊆ U) :
    ((Fo U R).filter (fun f => U.filter (fun x => f x ∈ R) = A)).card =
      (Fo (U \ A) A).card * R.card ^ A.card := by
  rw [← card_Pm, ← Finset.card_product]
  apply Finset.card_nbij'
    (fun f => ((fun x => if x ∈ A then x else f x), (fun x => if x ∈ A then f x else x)))
    (fun p x => if x ∈ A then p.2 x else p.1 x)
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter, mem_Fo] at hf
    obtain ⟨⟨hfix, hmap, ρ, hρ⟩, hfA⟩ := hf
    have hAiff : ∀ x, x ∈ A ↔ x ∈ U ∧ f x ∈ R := by
      intro x; rw [← hfA, Finset.mem_filter]
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm]
    refine ⟨⟨?_, ?_, ρ, ?_⟩, ?_, ?_⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp only [hxA, if_false]
        apply hfix
        intro hxU
        exact hx (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      simp only [hx.2, if_false]
      have h1 := hmap x hx.1
      have h2 : f x ∉ R := fun h => hx.2 ((hAiff x).mpr ⟨hx.1, h⟩)
      have h3 : f x ∈ U := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd h h2
      by_cases h4 : f x ∈ A
      · exact Finset.mem_union_right _ h4
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h3, h4⟩)
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      have := hρ x hx.1
      simp only [hx.2, if_false]
      exact this
    · intro x hx
      simp [hx]
    · intro x hx
      simp only [hx, if_true]
      exact ((hAiff x).mp hx).2
  · rintro ⟨g, h⟩ hgh
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
    obtain ⟨⟨gfix, gmap, ρ, hρ⟩, hfixh, hmaph⟩ := hgh
    rw [Finset.mem_coe, Finset.mem_filter, mem_Fo]
    refine ⟨⟨?_, ?_, fun x => if x ∈ U then ρ x + 1 else 0, ?_⟩, ?_⟩
    · intro x hx
      have hxA : x ∉ A := fun h' => hx (hA h')
      simp only [hxA, if_false]
      exact gfix x (fun h' => hx (Finset.mem_sdiff.mp h').1)
    · intro x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, if_true]
        exact Finset.mem_union_right _ (hmaph x hxA)
      · simp only [hxA, if_false]
        have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        rcases Finset.mem_union.mp this with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h').1
        · exact Finset.mem_union_left _ (hA h')
    · intro x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, if_true, hx]
        have hR := hmaph x hxA
        have hnU : h x ∉ U := fun h' => Finset.disjoint_left.mp hUR h' hR
        simp [hnU]
      · simp only [hxA, if_false, hx]
        have hx' : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        have := gmap x hx'
        have hgU : g x ∈ U := by
          rcases Finset.mem_union.mp this with h' | h'
          · exact (Finset.mem_sdiff.mp h').1
          · exact hA h'
        simp only [hgU, if_true]
        have := hρ x hx'
        dsimp only at this ⊢
        omega
    · ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxR⟩
        by_contra hxA
        simp only [hxA, if_false] at hxR
        have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        have hgU : g x ∈ U := by
          rcases Finset.mem_union.mp this with h' | h'
          · exact (Finset.mem_sdiff.mp h').1
          · exact hA h'
        exact Finset.disjoint_left.mp hUR hgU hxR
      · intro hxA
        refine ⟨hA hxA, ?_⟩
        simp only [hxA, if_true]
        exact hmaph x hxA
  · intro f _
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · rintro ⟨g, h⟩ hgh
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
    obtain ⟨⟨gfix, _, _⟩, hfixh, _⟩ := hgh
    ext x
    · by_cases hx : x ∈ A
      · simp only [hx, if_true]
        exact (gfix x (fun h' => (Finset.mem_sdiff.mp h').2 hx)).symm
      · simp [hx]
    · by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, if_false]
        exact (hfixh x hx).symm

theorem card_rec {U R : Finset α} (hUR : Disjoint U R) :
    (Fo U R).card = ∑ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => U.filter (fun x => f x ∈ R))
    (t := U.powerset)]
  · apply Finset.sum_congr rfl
    intro A hA
    exact card_fiber hUR (Finset.mem_powerset.mp hA)
  · intro f _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _

theorem card_empty_roots {U : Finset α} (hU : U.Nonempty) : (Fo U (∅ : Finset α)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨x, _, hx⟩ := exists_root hf hU
  simp at hx

theorem card_empty_U (R : Finset α) : (Fo (∅ : Finset α) R).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨id, ?_⟩
  ext f
  rw [mem_Fo, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩
    funext x
    exact h x (Finset.notMem_empty x)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), fun _ => 0, fun x hx =>
      absurd hx (Finset.notMem_empty x)⟩

def Tc (m k : ℕ) : ℕ := if m = 0 then 1 else k * (m + k) ^ (m - 1)

theorem sum_identity (n k : ℕ) :
    ∑ j ∈ range (n + 2), (n + 1).choose j • (Tc (n + 1 - j) j * k ^ j) = Tc (n + 1) k := by
  rw [Finset.sum_range_succ']
  have h0 : Tc (n + 1 - 0) 0 = 0 := by simp [Tc]
  rw [h0]
  simp only [zero_mul, smul_zero, add_zero]
  have hT : Tc (n + 1) k = k * (k + (n + 1)) ^ n := by
    rw [Tc, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; ring
  rw [hT, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_eq_mul]
  rcases Nat.lt_or_ge j n with hlt | hge
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + d + 1 := ⟨n - j - 1, by omega⟩
    have hsub : j + d + 1 + 1 - (j + 1) = d + 1 := by omega
    have hsub2 : j + d + 1 - j = d + 1 := by omega
    rw [hsub, hsub2]
    have hTc : Tc (d + 1) (j + 1) = (j + 1) * (j + d + 1 + 1) ^ d := by
      rw [Tc, if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel]; ring
    rw [hTc]
    have hc := Nat.add_one_mul_choose_eq (j + d + 1) j
    calc (j + d + 1 + 1).choose (j + 1) * ((j + 1) * (j + d + 1 + 1) ^ d * k ^ (j + 1))
        = ((j + d + 1 + 1).choose (j + 1) * (j + 1)) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
          ring
      _ = ((j + d + 1 + 1) * (j + d + 1).choose j) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
          rw [hc]
      _ = _ := by simp only [Nat.cast_id]; ring
  · have hj : j = n := le_antisymm hjn hge
    subst hj
    simp [Tc]
    ring

theorem card_Fo : ∀ m : ℕ, ∀ U R : Finset α, U.card = m → Disjoint U R →
    (Fo U R).card = Tc m R.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U R hm hUR
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [Finset.card_eq_zero.mp hm, card_empty_U]
      simp [Tc]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [card_rec hUR]
      have key : ∀ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card =
          Tc (n + 1 - A.card) A.card * R.card ^ A.card := by
        intro A hA
        rw [Finset.mem_powerset] at hA
        congr 1
        rcases Finset.eq_empty_or_nonempty A with hAe | hAne
        · subst hAe
          rw [Finset.sdiff_empty, card_empty_roots hUne]
          simp [Tc]
        · have hcard : (U \ A).card = n + 1 - A.card := by
            rw [Finset.card_sdiff_of_subset hA, hm]
          apply ih (n + 1 - A.card) (by have := hAne.card_pos; omega) _ _ hcard
          exact Finset.sdiff_disjoint
      rw [Finset.sum_congr rfl key]
      rw [Finset.sum_powerset_apply_card (fun j => Tc (n + 1 - j) j * R.card ^ j), hm]
      exact sum_identity n R.card


/-- edges of a parent map -/
def Phi (r : α) (f : α → α) : Set (Sym2 α) :=
  (fun x => s(x, f x)) '' ((univ.erase r : Finset α) : Set α)

theorem injOn_edge {r : α} {f : α → α} {ρ : α → ℕ}
    (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
    Set.InjOn (fun x => s(x, f x)) ((univ.erase r : Finset α) : Set α) := by
  intro x hx y hy hxy
  simp only [Sym2.eq_iff] at hxy
  rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have a := hρ x hx
    have b := hρ y hy
    rw [h2] at a
    rw [← h1] at b
    omega

theorem ncard_Phi {r : α} {f : α → α} {ρ : α → ℕ}
    (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
    (Phi r f).ncard = Fintype.card α - 1 := by
  unfold Phi
  rw [(injOn_edge hρ).ncard_image, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

theorem exists_closer {G : SimpleGraph α} {x r : α} (h : G.Reachable x r) (hx : x ≠ r) :
    ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl hx
  | cons hadj w' =>
    refine ⟨_, hadj, lt_of_le_of_lt (SimpleGraph.dist_le w') ?_⟩
    rw [← hw, SimpleGraph.Walk.length_cons]
    omega

section
variable {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r})
include hf

theorem Fo_fix : f r = r := by
  rw [mem_Fo] at hf
  exact hf.1 r (by simp)

theorem Fo_rank : ∃ ρ : α → ℕ, ∀ x ∈ univ.erase r, ρ (f x) < ρ x := by
  rw [mem_Fo] at hf
  exact hf.2.2

theorem Fo_ne {x : α} (hx : x ≠ r) : f x ≠ x := by
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  intro h
  have := hρ x (by simp [hx])
  rw [h] at this
  omega

theorem Phi_sub_top : Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet := by
  rintro e ⟨x, hx, rfl⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  have hx' : x ≠ r := by simpa using hx
  exact (Fo_ne hf hx').symm

theorem Phi_adj {x : α} (hx : x ≠ r) : (SimpleGraph.fromEdgeSet (Phi r f)).Adj x (f x) := by
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨x, by simp [hx], rfl⟩, (Fo_ne hf hx).symm⟩

theorem Phi_reach (x : α) : (SimpleGraph.fromEdgeSet (Phi r f)).Reachable x r := by
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  induction hn : ρ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = r
    · subst hx; rfl
    · have hlt := hρ x (by simp [hx])
      exact (Phi_adj hf hx).reachable.trans (ih _ (hn ▸ hlt) (f x) rfl)

theorem Phi_tree : (SimpleGraph.fromEdgeSet (Phi r f)).IsTree := by
  have : Nonempty α := ⟨r⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (Phi_reach hf u).trans (Phi_reach hf v).symm⟩, ?_⟩
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hd : Phi r f \ Sym2.diagSet = Phi r f := by
    ext e
    refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
    have h1 := Phi_sub_top hf he
    rw [SimpleGraph.edgeSet_top] at h1
    exact h1
  rw [hd, ncard_Phi hρ]
  have : 0 < Fintype.card α := Fintype.card_pos
  omega

theorem dist_dec : ∀ x ∈ univ.erase r, (SimpleGraph.fromEdgeSet (Phi r f)).dist (f x) r <
    (SimpleGraph.fromEdgeSet (Phi r f)).dist x r := by
  intro x hx
  induction hn : (SimpleGraph.fromEdgeSet (Phi r f)).dist x r using Nat.strong_induction_on
    generalizing x with
  | _ n ih =>
    have hxr : x ≠ r := by simpa using hx
    obtain ⟨p, hadj, hp⟩ := exists_closer (Phi_reach hf x) hxr
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨z, hz, hze⟩, _⟩ := hadj
    simp only [Sym2.eq_iff] at hze
    rcases hze with ⟨hz1, h2⟩ | ⟨hz1, h2⟩
    · subst hz1; rw [← hn, h2]; exact hp
    · subst hz1
      have := ih _ (hn ▸ hp) z hz rfl
      rw [h2] at this
      omega

end

theorem Phi_inj {r : α} {f g : α → α} (hf : f ∈ Fo (univ.erase r) {r})
    (hg : g ∈ Fo (univ.erase r) {r}) (h : Phi r f = Phi r g) : f = g := by
  funext x
  by_cases hx : x = r
  · subst hx; rw [Fo_fix hf, Fo_fix hg]
  · have hxU : x ∈ univ.erase r := by simp [hx]
    have hmem : s(x, g x) ∈ Phi r f := by rw [h]; exact ⟨x, hxU, rfl⟩
    obtain ⟨z, hz, hze⟩ := hmem
    simp only [Sym2.eq_iff] at hze
    rcases hze with ⟨rfl, h1⟩ | ⟨hz1, h2⟩
    · exact h1
    · have a := dist_dec hf z hz
      have b := dist_dec hg x hxU
      rw [← h] at b
      rw [h2, hz1] at a
      omega

theorem Phi_surj {r : α} {T : Set (Sym2 α)} (hT : T ⊆ (⊤ : SimpleGraph α).edgeSet)
    (htree : (SimpleGraph.fromEdgeSet T).IsTree) :
    ∃ f ∈ Fo (univ.erase r) {r}, Phi r f = T := by
  classical
  set G := SimpleGraph.fromEdgeSet T with hG
  have hp : ∀ x, x ≠ r → ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r :=
    fun x hx => exists_closer (htree.connected.preconnected x r) hx
  let f : α → α := fun x => if h : x = r then r else Classical.choose (hp x h)
  have hfx : ∀ x (h : x ≠ r), f x = Classical.choose (hp x h) := by
    intro x h; simp [f, h]
  have hfo : f ∈ Fo (univ.erase r) {r} := by
    rw [mem_Fo]
    refine ⟨?_, ?_, fun x => G.dist x r, ?_⟩
    · intro x hx
      have : x = r := by simpa using hx
      subst this; simp [f]
    · intro x _
      by_cases h : f x = r
      · simp [h]
      · simp [h]
    · intro x hx
      have hxr : x ≠ r := by simpa using hx
      rw [hfx x hxr]
      exact (Classical.choose_spec (hp x hxr)).2
  refine ⟨f, hfo, ?_⟩
  obtain ⟨ρ, hρ⟩ := Fo_rank hfo
  apply Set.eq_of_subset_of_ncard_le
  · rintro e ⟨x, hx, rfl⟩
    have hxr : x ≠ r := by simpa using hx
    have := (Classical.choose_spec (hp x hxr)).1
    rw [← hfx x hxr, hG, SimpleGraph.fromEdgeSet_adj] at this
    exact this.1
  · rw [ncard_Phi hρ]
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
    have hd : T \ Sym2.diagSet = T := by
      ext e
      refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
      have h1 := hT he
      rw [SimpleGraph.edgeSet_top] at h1
      exact h1
    rw [hd] at h1
    omega
  · exact Set.toFinite T

theorem cayley_gen (r : α) (h2 : 2 ≤ Fintype.card α) :
    {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
      Fintype.card α ^ (Fintype.card α - 2) := by
  have hset : {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree} =
      (Phi r) '' ((Fo (univ.erase r) {r} : Finset (α → α)) : Set (α → α)) := by
    ext T
    constructor
    · rintro ⟨hT, htree⟩
      obtain ⟨f, hf, rfl⟩ := Phi_surj (r := r) hT htree
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Phi_sub_top hf, Phi_tree hf⟩
  rw [hset, Set.InjOn.ncard_image (fun f hf g hg h => Phi_inj hf hg h), Set.ncard_coe_finset,
    card_Fo (Fintype.card α - 1) _ _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]) (by simp)]
  simp only [Tc, Finset.card_singleton]
  rw [if_neg (by omega), one_mul]
  congr 1
  omega


end OMA.CayleyH2Aux

private theorem cliqueTrees : ∀ k : ℕ, 3 ≤ k → OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k^(k-2) := by
  intro k hk
  rw [OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees]
  have h := OMA.CayleyH2Aux.cayley_gen (α := Fin k) ⟨0, by omega⟩ (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  exact h


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.lean
-- Credit: @perturbedmuffin, small-prime block, clique bound and adapted induction.
namespace CompositeTrees

private theorem small_prime_block (B : ℕ) (m : ℕ → ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) →
      ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ^ m p ∣ n ∧ 3 ≤ n / p ^ m p := by
  classical
  let U := ∏ p ∈ B.primesLE, p ^ m p
  refine ⟨3*(U+1), ?_⟩
  intro n hn hsmooth
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ B.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hsmooth p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hpos : ∀ p ∈ B.primesLE, 1 ≤ p ^ m p :=
    fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
  have hex : ∃ p ∈ n.primeFactors, m p ≤ n.factorization p := by
    by_contra! h
    have hle : n ≤ U := calc
      n = _ := Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ ∏ p ∈ n.primeFactors, p ^ m p := Finset.prod_le_prod' fun p hp =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).le
      _ ≤ U := Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => hpos p hp
    omega
  obtain ⟨p, hp, hpow⟩ := hex
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hUB : p ^ m p ≤ U := Finset.single_le_prod' hpos (hsub hp)
  refine ⟨p, hprime, (Nat.mem_primesLE.mp (hsub hp)).1,
    (hprime.pow_dvd_iff_le_factorization hn0).mpr hpow, ?_⟩
  apply (Nat.le_div_iff_mul_le (pow_pos hprime.pos _)).mpr
  omega

private theorem cheap_prime_power_of_clique (a : ℕ → ℕ)
    (hcayley : ∀ k : ℕ, 3 ≤ k → a (k ^ (k - 2)) ≤ k)
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 3 ≤ p ^ m ∧ (a (p ^ m) : ℝ) ≤ ε * Real.log (p ^ m : ℕ) := by
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨u, hu⟩ := exists_nat_gt (3 / (ε * Real.log p))
  let j := u+2
  let k := p^j
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hk4 : 4 ≤ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have h3 : 3 ≤ ε*(j:ℝ)*Real.log p := by
    have h : 3 < (u:ℝ) * (ε * Real.log p) := (div_lt_iff₀ (mul_pos hε hlog)).mp hu
    have hle : (u:ℝ) ≤ j := by exact_mod_cast (show u ≤ j by dsimp [j]; omega)
    have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hε hlog).le
    linarith only [h, hmul]
  let m := j*(k-2)
  have hpow : p^m = k^(k-2) := by dsimp [m,k]; rw [pow_mul]
  refine ⟨m, ?_, ?_⟩
  · rw [hpow]
    calc
      3 ≤ k := by omega
      _ = k^1 := by simp
      _ ≤ k^(k-2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hab : (a (p^m):ℝ) ≤ k := by exact_mod_cast (hpow ▸ hcayley k (by omega) : a (p^m) ≤ k)
    have hk : (k:ℝ) ≤ 3*((k-2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k-2) by omega)
    have hprod := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ((k-2:ℕ):ℝ) by positivity)
    push_cast [Real.log_pow]
    dsimp only [m]
    push_cast only [Nat.cast_mul]
    linarith only [hab, hk, hprod]

private lemma bound_from_factor_removal (a : ℕ → ℕ)
    (hmul : ∀ d q : ℕ, 3 ≤ d → 3 ≤ q → a (d*q) ≤ a d + a q)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (hstep : ∀ n : ℕ, N ≤ n → ¬ n.Prime → (a n : ℝ) ≤ ε * Real.log n ∨
      ∃ d q : ℕ, 3 ≤ d ∧ 3 ≤ q ∧ ¬ q.Prime ∧ n = d*q ∧ (a d : ℝ) ≤ ε * Real.log d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n → ¬ n.Prime → (a n : ℝ) ≤ ε * Real.log n + C := by
  let C : ℕ := ∑ i ∈ Finset.range N, a i
  refine ⟨C, by positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn comp
    by_cases hsmall : n < N
    · have hcap : a n ≤ C := Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_range.mpr hsmall)
      have hcap' : (a n:ℝ) ≤ C := by exact_mod_cast hcap
      have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
      linarith [mul_nonneg hε.le hlog]
    · rcases hstep n (Nat.le_of_not_gt hsmall) comp with hu | ⟨d,q,hd,hq,nq,rfl,hgood⟩
      · exact hu.trans (le_add_of_nonneg_right (by positivity))
      · have hlt : q < d*q := by nlinarith [Nat.mul_le_mul_right q hd]
        have hind := ih q hlt hq nq
        have hprod : (a (d*q):ℝ) ≤ (a d:ℝ) + a q := by exact_mod_cast hmul d q hd hq
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0))
          (by exact_mod_cast (by omega : q ≠ 0))]
        linarith

private lemma first_factor {n : ℕ} (big : 1 < n) (np : ¬ n.Prime) :
    ∃ p r : ℕ, p.Prime ∧ 1 < r ∧ n = p*r := by
  obtain ⟨p,hp,r,e⟩ := Nat.exists_prime_and_dvd big.ne'
  refine ⟨p,r,hp,?_,e⟩
  have rn : r ≠ 0 := by rintro rfl; simp at e; omega
  have ro : r ≠ 1 := by rintro rfl; simp at e; exact np (e.symm ▸ hp)
  omega

private lemma split (a : ℕ → ℕ) (ε : ℝ) (B : ℕ)
    (pairs : ∀ p q : ℕ, p.Prime → q.Prime → B ≤ p*q →
      (a (p*q) : ℝ) ≤ ε * Real.log (p*q : ℕ))
    (triples : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → B ≤ p*q*r →
      (a (p*q*r) : ℝ) ≤ ε * Real.log (p*q*r : ℕ))
    (power : ∀ p : ℕ, p.Prime → ∃ j : ℕ, 3 ≤ p^j ∧ (a (p^j) : ℝ) ≤ ε * Real.log (p^j : ℕ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ n.Prime → (a n : ℝ) ≤ ε * Real.log n ∨
      ∃ d q : ℕ, 3 ≤ d ∧ 3 ≤ q ∧ ¬ q.Prime ∧ n = d*q ∧ (a d : ℝ) ≤ ε * Real.log d := by
  classical
  choose! m hm using power
  obtain ⟨N,hN⟩ := small_prime_block B (fun p => m p + 2)
  refine ⟨N+B+3, ?_⟩
  intro n hn composite
  by_cases smooth : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B
  · obtain ⟨p,pr,_,⟨t,eq⟩,_⟩ := hN n (by omega) smooth
    have splitN : n = p^(m p) * (p^2*t) := by rw [eq,pow_add,mul_assoc]
    have tp : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,mul_zero] at eq
      omega
    have pp := pr.two_le
    have pt := (Nat.le_mul_of_pos_right (p^2) tp)
    have small : 3 ≤ p^2*t := by nlinarith
    have np : ¬ (p^2*t).Prime := by
      apply Nat.not_prime_of_dvd_of_ne (show p ∣ p^2*t from
        dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) t) pr.ne_one
      nlinarith
    exact Or.inr ⟨_,_,(hm p pr).1,small,np,splitN,(hm p pr).2⟩
  · push Not at smooth
    obtain ⟨p,hp,⟨u,eq⟩,gt⟩ := smooth
    have up : 1 < u := by
      have u0 : u ≠ 0 := by rintro rfl; simp at eq; omega
      have u1 : u ≠ 1 := by rintro rfl; simp at eq; exact composite (eq.symm ▸ hp)
      omega
    by_cases upr : u.Prime
    · left
      rw [eq]
      exact pairs _ _ hp upr (by omega)
    obtain ⟨q,r,hq,rp,prod⟩ := first_factor up upr
    have fac : n = p*q*r := by rw [eq,prod,mul_assoc]
    by_cases rpr : r.Prime
    · left
      rw [fac]
      exact triples _ _ _ hp hq rpr (by omega)
    have r3 : 3 ≤ r := by
      have ne : r ≠ 2 := by rintro rfl; exact rpr Nat.prime_two
      omega
    have pq : 3 ≤ p*q := by nlinarith [hp.two_le,hq.two_le]
    have cut : B ≤ p*q := gt.le.trans (Nat.le_mul_of_pos_right p hq.pos)
    exact Or.inr ⟨p*q,r,pq,r3,rpr,fac,pairs p q hp hq cut⟩

end CompositeTrees

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1.H1 := by
  intro ε he B pairs triples
  have complete (k : ℕ) (hk : 3 ≤ k) : α (k^(k-2)) ≤ k :=
    Nat.sInf_le ⟨⊤,cliqueTrees k hk⟩
  obtain ⟨N,hn⟩ := CompositeTrees.split α ε B pairs triples
    (CompositeTrees.cheap_prime_power_of_clique α complete ε he)
  exact CompositeTrees.bound_from_factor_removal α joinTrees he N hn
