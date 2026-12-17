import FormalConjectures.OEIS.«105210»

/-!
Two trajectories meet exactly when the difference of their ternary
indicator series is rational. The nontrivial direction uses arbitrarily
long common gaps obtained near squares of factorials. H2 is the arithmetic
question for the five specific starting values.
-/
namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R2
open OeisA105210

def H1 : Prop :=
  ∀ j k : ℕ, sequenceSet j ∩ sequenceSet k = ∅ ↔
    Irrational (∑' i : ℕ, ((sequenceSet j).indicator (fun _ => (1:ℝ)) i -
        (sequenceSet k).indicator (fun _ => (1:ℝ)) i) * (1/3)^i)

def H2 : Prop :=
  ∀ j k : ℕ, j ∈ ({1,393,412,668,932} : Set ℕ) →
    k ∈ ({1,393,412,668,932} : Set ℕ) → j ≠ k →
    Irrational (∑' i : ℕ, ((sequenceSet j).indicator (fun _ => (1:ℝ)) i -
        (sequenceSet k).indicator (fun _ => (1:ℝ)) i) * (1/3)^i)

theorem main : H1 → H2 → type_of% @OeisA105210.conjecture_disjoint_starting_values := by
  intro criterion arithmetic j k hj hk hne
  exact (criterion j k).mpr (arithmetic j k hj hk hne)

theorem converse (h : H1) (disjoint : type_of% @OeisA105210.conjecture_disjoint_starting_values) :
    H2 := by
  intro j k hj hk hne
  exact (h j k).mp (disjoint j k hj hk hne)

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R2
