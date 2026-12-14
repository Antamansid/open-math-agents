import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2
import Mathlib

/-!
One finite test size at a time for tournament anti-Sidorenko orientations.
The test counts only injections, and the orientation may depend on the
size. Sampling with replacement transfers such a bound to all hosts with
an explicit falling-factorial loss. Finite pigeonholing then gives a
single orientation with no loss. The missing step is the finite test H3.
-/
namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (e n : ℕ),
    (∀ G : Digraph (Fin n), G.IsTournament →
      2^e * Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → G.Adj (f x) (f y)} ≤
        n^Fintype.card V) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
      [DecidableRel G.Adj], G.IsTournament →
      2^e * D.homCount G * n.descFactorial (Fintype.card V) ≤
        n^Fintype.card V * Fintype.card W ^ Fintype.card V

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (P : Digraph V → Prop) (e : ℕ),
    (∀ L : ℕ, ∃ n ≥ L, ∃ D : Digraph V, P D ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        2^e * D.homCount G * n.descFactorial (Fintype.card V) ≤
          n^Fintype.card V * Fintype.card W ^ Fintype.card V) →
    ∃ D : Digraph V, P D ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1/2 : ℝ)^e

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    (∃ z : V, 3 ≤ T.degree z) →
    ∀ L : ℕ, ∃ n ≥ L, ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ G : Digraph (Fin n), G.IsTournament →
        2^T.edgeFinset.card * Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → G.Adj (f x) (f y)} ≤
          n^Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2.H2 := by
  intro sample uniform test V _ _ T _ ht hn hb
  apply uniform (fun D => D.IsOrientation T) T.edgeFinset.card
  intro L
  obtain ⟨n,hL,D,hD,hh⟩ := test T ht hn hb L
  exact ⟨n,hL,D,hD,sample D T.edgeFinset.card n hh⟩

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3

