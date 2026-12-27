import OMAReductions.R_oeis_a097977_R1
import Mathlib

/-! Explicit witness range for A097977. Primality of the shift and
distinctness of the factors are verified separately. Minimality is
not required in the existence problem. -/

namespace OMA.R_oeis_a097977_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 31 → ∃ p : ℕ,
    p.Prime ∧ Squarefree (p+n) ∧ (p+n).primeFactors.card = n

def H2 : Prop :=
  ∀ n : ℕ, 31 < n → ∃ p : ℕ,
    p.Prime ∧ Squarefree (p+n) ∧ (p+n).primeFactors.card = n

theorem main : H1 → H2 → OMA.R_oeis_a097977_R1.H2 := by
  intro small tail n hn
  by_cases le : n ≤ 31
  · exact small n hn le
  exact tail n (by omega)

end OMA.R_oeis_a097977_R1_H2_R2
