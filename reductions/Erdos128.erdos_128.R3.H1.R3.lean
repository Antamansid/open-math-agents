import OMAReductions.R_Erdos128_erdos_128_R3
import Mathlib

/-! Erdős 128 via a local degree threshold. Inspired by @horobeanu
(desk note 858132) on sorted completions of independent sets.
For a seed A and pool B, filling r positions charges twice the
degree into A and at most min(r-1,degree into B) per vertex.
The choice of r vertices is eliminated by an integer dual formula.
H2 proposes a sufficient local condition. It includes pairs of
independent pools and also the full complement of a seed. -/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R3
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (r : ℕ), Disjoint A B → G.IsIndepSet (A : Set V) →
    r ≤ B.card → Fintype.card V ≤ 2*(A.card+r)+1 →
    (let w := fun x => 2*(A.filter (G.Adj x)).card + min (r-1) (B.filter (G.Adj x)).card
    ∀ t : ℕ, (t=0 ∨ ∃ x ∈ B, w x=t) →
      25*(r*t) ≤ Fintype.card V ^ 2 + 25*(∑ x ∈ B, (t-w x))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ (A B : Finset V) (r : ℕ), Disjoint A B ∧ G.IsIndepSet (A : Set V) ∧
    (G.IsIndepSet (B : Set V) ∨ ∀ x : V, x ∈ A ∨ x ∈ B) ∧
    r ≤ B.card ∧ Fintype.card V ≤ 2*(A.card+r)+1 ∧
    let w := fun x => 2*(A.filter (G.Adj x)).card + min (r-1) (B.filter (G.Adj x)).card
    ∀ t : ℕ, (t=0 ∨ ∃ x ∈ B, w x=t) →
      25*(r*t) ≤ Fintype.card V ^ 2 + 25*(∑ x ∈ B, (t-w x))

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H1 := by
  intro transfer search V _ G tri div col expand inv cover
  obtain ⟨A,B,r,dis,ind,_,size,enough,test⟩ := search V G tri div col expand inv cover
  exact transfer V G A B r dis ind size enough test

end OMA.R_Erdos128_erdos_128_R3_H1_R3

