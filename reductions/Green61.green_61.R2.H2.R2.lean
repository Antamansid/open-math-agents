import OMAReductions.R_Green61_green_61_R2
import Mathlib

/-!
Select a subfamily B on the right, retaining at least half the squares.
Every deletion must cost many roots. For each sufficiently large subset
Y of B this forces a lower bound for the divisor sum over the distinct
positive differences of Y. As the divisor set of zero is empty, the sum
can use natural subtraction without a separate positivity filter.
-/

namespace OMA.R_Green61_green_61_R2_H2_R2

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 0 < n → (Icc 1 n).image (· ^ 2) ⊆ A + A →
    let R := fun B : Finset ℕ => ((Icc 1 n).filter (fun i => i^2 ∈ A+B)).card
    ∃ B ⊆ A, n ≤ 2*R B ∧
      (∀ Y ⊆ B, n*Y.card + 2*A.card*R (B \ Y) ≤ 2*A.card*R B) ∧
      ∀ Y ⊆ B, 4*A.card^2 ≤ n*Y.card →
        (n*Y.card)^2 ≤ 16*A.card^3 * ∑ d ∈ Y-Y, d.divisors.card

def H2 : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (A B : Finset ℕ), B ⊆ A →
    let R := fun C : Finset ℕ => ((Icc 1 n).filter (fun i => i^2 ∈ A+C)).card
    n ≤ 2*R B →
    (∀ Y ⊆ B, n*Y.card + 2*A.card*R (B \ Y) ≤ 2*A.card*R B) →
    (∀ Y ⊆ B, 4*A.card^2 ≤ n*Y.card →
        (n*Y.card)^2 ≤ 16*A.card^3 * ∑ d ∈ Y-Y, d.divisors.card) →
    n ^ j ≤ A.card ^ (j+1)

theorem main : H1 → H2 → OMA.R_Green61_green_61_R2.H2 := by
  intro extract bound j
  obtain ⟨N,hN⟩ := bound j
  refine ⟨N+1,?_⟩
  intro n hn A ha
  obtain ⟨B,hB,half,loss,divisors⟩ := extract n A (by omega) ha
  exact hN n (by omega) A B hB half loss divisors

end OMA.R_Green61_green_61_R2_H2_R2
