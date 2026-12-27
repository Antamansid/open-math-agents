import OMAReductions.R_oeis_a291855_R1
import Mathlib

/-! A longer finite check without the trinomial premise and a periodic
obstruction for the tail. In particular 4253 is excluded by a quartic
factor over the field of two elements. -/

namespace OMA.R_oeis_a291855_R1_H2_R2

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 4252 → n%3 = 2 → (n%8 = 3 ∨ n%8 = 5) →
    (2^n-1).Prime → ¬ (2^n + 2^((n+1)/2)+1).Prime

/-- A finite coprimality test for every shorter period. -/
def H2 : Prop :=
  ∀ n : ℕ, 15 < n → Irreducible (X^n+X^2+1 : Polynomial (ZMod 2)) →
    n%15 ≠ 8 ∧ ∀ m : ℕ, 0 < m → m < n →
      IsCoprime (X^m-1 : Polynomial (ZMod 2)) (X^(n%m)+X^2+1)

def H3 : Prop :=
  ∀ n : ℕ, 4253 < n → n%3 = 2 → (n%8 = 3 ∨ n%8 = 5) → n%15 ≠ 8 →
    (∀ m : ℕ, 0 < m → m < n →
      IsCoprime (X^m-1 : Polynomial (ZMod 2)) (X^(n%m)+X^2+1)) →
    (2^n-1).Prime → Irreducible (X^n+X^2+1 : Polynomial (ZMod 2)) →
    ¬ (2^n + 2^((n+1)/2)+1).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a291855_R1.H2 := by
  intro small obstruction tail n lo h3 h8 prime irr
  by_cases hn : n ≤ 4252
  · exact small n lo hn h3 h8 prime
  obtain ⟨avoid,tests⟩ := obstruction n (by omega) irr
  exact tail n (by omega) h3 h8 avoid tests prime irr

end OMA.R_oeis_a291855_R1_H2_R2
