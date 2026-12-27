import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2
import Mathlib

/-!
For a fixed base a > 1 consider the divisibility chain A(n) = a^(n!) - 1.
A prime first appearing in A(n+1) must exceed n+1, since otherwise
its Fermat exponent divides n!. Thus it cannot divide the new exponent.
The power criterion from the parent detects the Wieferich primes exactly
as those entering with multiplicity at least two.

The remaining question concerns square divisors in consecutive terms
of a single integer sequence. Requiring coprimality with A(n) discards
the automatic growth of old multiplicities under exponentiation.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R2

/-- Fixed-base characterization with arbitrary integer square divisors. -/
def H1 : Prop := ∀ a : ℕ, 1 < a →
  ({p : ℕ | IsWieferichPrimeBase a p}.Infinite ↔
    ∀ N : ℕ, ∃ n ≥ N, ∃ d : ℕ, 1 < d ∧ Nat.Coprime d (a ^ n.factorial - 1) ∧
      d ^ 2 ∣ a ^ (n+1).factorial - 1)

/-- Arbitrarily late square divisors coprime to the preceding term. -/
def H2 : Prop := ∀ a : ℕ, a.Prime →
  ∀ N : ℕ, ∃ n ≥ N, ∃ d : ℕ, 1 < d ∧ Nat.Coprime d (a ^ n.factorial - 1) ∧
    d ^ 2 ∣ a ^ (n+1).factorial - 1

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2.H1 := by
  intro criterion squares a ha
  exact (criterion a ha.one_lt).2 (squares a ha)

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R2
