import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1
import Mathlib

/-!
Mark the vertices of all triangles. An involution only has to choose
edges incident to the marked set. All remaining vertices are outside
every triangle, where extension is tested by Tutte obstructions.
The colors of edges encode forbidden matchings, not a proper coloring.
Both reformulations are exact and work for overlapping triangles.
-/
namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1
open SimpleGraph BergeFulkersonConjecture

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (A : Set V),
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ g : V → V, Function.Involutive g ∧
        (∀ v ∈ A, g v ≠ v) ∧
        (∀ v, g v ≠ v → (v ∈ A ∨ g v ∈ A) ∧ G.Adj v (g v)) ∧
        ∀ U, ¬ (G.induce {v | g v = v}).IsTutteViolator U

def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V),
    (∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)) ↔
      ∃ c : Sym2 V → Fin 3, ∀ i : Fin 3,
        ∃ M : (G.deleteEdges {e | c e = i}).Subgraph, M.IsPerfectMatching

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  IsCubic G → G.IsBridgeless →
  (∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b) →
  (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
    c s(v, w) = c s(v, z) → w = z) →
  (∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
  let A := {v : V | ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y}
  ∃ c : Sym2 V → Fin 3, ∀ i : Fin 3,
    let H := G.deleteEdges {e | c e = i}
    ∃ g : V → V, Function.Involutive g ∧
      (∀ v ∈ A, g v ≠ v) ∧
      (∀ v, g v ≠ v → (v ∈ A ∨ g v ∈ A) ∧ H.Adj v (g v)) ∧
      ∀ U, ¬ (H.induce {v | g v = v}).IsTutteViolator U

theorem main : H1 → H2 → H3 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1.H1 := by
  intro patch colors residual V _ _ G _ cubic bridge claw hard triangle
  obtain ⟨c,hc⟩ := residual G cubic bridge claw hard triangle
  refine (colors G).mpr ⟨c,fun i => ?_⟩
  let A := {v : V | ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y}
  exact (patch _ A).mpr (hc i)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H1_R1
