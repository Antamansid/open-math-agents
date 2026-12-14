import OMAReductions.R_erdos_167_R2
import Mathlib

/-!
Pick a minimum edge cover of the triangles. For each cover edge choose
a triangle exposed when just this edge is restored. The conflict graph
of the choices joins witnesses sharing at least two vertices. A bipartite
conflict graph or sufficient Caro-Wei mass gives the desired packing.
H3 retains only the case where every choice fails both tests.
-/
namespace OMA.R_erdos_167_R2_H2_R2
open OMA.S_erdos_167

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ G.edgeSet) ∧
      (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3 ∧
      (∀ D : Finset (Sym2 V), (G.deleteEdges (D : Set (Sym2 V))).CliqueFree 3 →
        F.card ≤ D.card) ∧
      ∃ w : Sym2 V → Finset V, (∀ e ∈ F, G.IsNClique 3 (w e) ∧
        (G.deleteEdges (↑(F.erase e) : Set (Sym2 V))).IsNClique 3 (w e))

def H2 : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (w : Sym2 V → Finset V),
    (∀ e ∈ F, G.IsNClique 3 (w e)) →
    (∃ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T ∧ F.card ≤ 2*T.card) ∨
      (((∀ b : Sym2 V → Bool, ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ b e = b f ∧
          2 ≤ (w e ∩ w f).card) ∧
        (2 : ℚ) * (∑ e ∈ F, (1 : ℚ) /
          (F.filter (fun f => 2 ≤ (w e ∩ w f).card)).card) < F.card))

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard) →
    (∀ v, (∃ w, G.Adj v w) →
      5 ≤ ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard) →
    ∀ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ G.edgeSet) →
      (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3 →
      (∀ D : Finset (Sym2 V), (G.deleteEdges (D : Set (Sym2 V))).CliqueFree 3 →
        F.card ≤ D.card) →
      (∃ w : Sym2 V → Finset V, (∀ e ∈ F, G.IsNClique 3 (w e) ∧
        (G.deleteEdges (↑(F.erase e) : Set (Sym2 V))).IsNClique 3 (w e))) →
      (∀ w : Sym2 V → Finset V, (∀ e ∈ F, G.IsNClique 3 (w e) ∧
        (G.deleteEdges (↑(F.erase e) : Set (Sym2 V))).IsNClique 3 (w e)) →
        (∀ b : Sym2 V → Bool, ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ b e = b f ∧
          2 ≤ (w e ∩ w f).card) ∧
        (2 : ℚ) * (∑ e ∈ F, (1 : ℚ) /
          (F.filter (fun f => 2 ≤ (w e ∩ w f).card)).card) < F.card) →
      ∃ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T ∧ F.card ≤ 2*T.card

theorem main : H1 → H2 → H3 → OMA.R_erdos_167_R2.H2 := by
  intro minimum alternative hard V _ _ G htwo hfive
  obtain ⟨F,hedge,hfree,hmin,hex⟩ := minimum G
  suffices ∃ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T ∧ F.card ≤ 2*T.card by
    obtain ⟨T,ht,hcard⟩ := this
    exact ⟨T,F,ht,hcard,hedge,hfree⟩
  by_contra hn
  apply hn
  apply hard G htwo hfive F hedge hfree hmin hex
  intro w hw
  exact (alternative G F w (fun e he => (hw e he).1)).resolve_left hn

end OMA.R_erdos_167_R2_H2_R2
