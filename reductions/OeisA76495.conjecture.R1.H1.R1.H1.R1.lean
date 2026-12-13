import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1
import Mathlib

/-! Quadratic residue tests on every geometric subblock. For multiplier two
and a multiple of five, the tests give a size barrier and exponent restrictions. -/
namespace OMA.R_OeisA76495_conjecture_R1_H1_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n k : ℕ, Odd n → 5 ≤ n.primeFactors.card → IsSquare n → sigma 1 n = k*n+5 →
    (∀ p ∈ n.primeFactors, ∀ a : ℕ, a ∣ n.factorization p + 1 →
      ∀ t : ℕ, t ∣ ∑ i ∈ range a, p^i → jacobiSym (-(5:ℤ)*k) t ≠ -1) ∧
    (k = 2 → 5 ∣ n → ∀ q ∈ n.primeFactors, q%5=1 → n.factorization q%10=4 →
      (∀ d : ℕ, d ∣ n.factorization 5 + 1 → d%8=1 ∨ d%8=7) ∧
        q%20=1 ∧ 41 ≤ q ∧ 5^6*q^4 ∣ n ∧ 115445096927015625 ≤ n)

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n.primeFactors.card → IsSquare n →
    (∀ p ∈ n.primeFactors,
      p ^ n.factorization p ∣ sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    (5 ∣ n → ∃! q : ℕ, q ∈ n.primeFactors ∧ q % 5 = 1 ∧
      n.factorization q % 10 = 4 ∧ ¬ 25 ∣ sigma 1 (q ^ n.factorization q)) →
    ∀ k : ℕ, sigma 1 n = k*n+5 →
    (∀ p ∈ n.primeFactors, ∀ a : ℕ, a ∣ n.factorization p + 1 →
      ∀ t : ℕ, t ∣ ∑ i ∈ range a, p^i → jacobiSym (-(5:ℤ)*k) t ≠ -1) →
    (k = 2 → 5 ∣ n → ∀ q ∈ n.primeFactors, q%5=1 → n.factorization q%10=4 →
      (∀ d : ℕ, d ∣ n.factorization 5 + 1 → d%8=1 ∨ d%8=7) ∧
        q%20=1 ∧ 41 ≤ q ∧ 5^6*q^4 ∣ n ∧ 115445096927015625 ≤ n) → False

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1_H1_R1.H1 := by
  intro tests residual n hn size sq blocks five rem
  let k := sigma 1 n / n
  have eq : sigma 1 n = k*n+5 := by
    have e := Nat.mod_add_div (sigma 1 n) n
    rw [rem,add_comm,mul_comm n] at e
    exact e.symm
  obtain ⟨test,large⟩ := tests n k hn size sq eq
  exact residual n hn size sq blocks five k eq test large

end OMA.R_OeisA76495_conjecture_R1_H1_R1_H1_R1
