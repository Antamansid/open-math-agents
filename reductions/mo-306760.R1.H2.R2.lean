import OMAReductions.R_mo_306760_R1
import Mathlib

/-! A parity restriction on all odd-exponent primes and a normal form
when the two-adic valuation is one. -/
namespace OMA.R_mo_306760_R1_H2_R2
open Finset OMA.S_mo_306760

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p*p ∣ n) → nonunitaryDivisorSum n = n →
    let s := n.primeFactors.filter (fun p => Odd (n.factorization p))
    (∏ p ∈ s, (p+1)) ∣ n ∧
    ((∃ q r : ℕ, q.Prime ∧ q%4=1 ∧ n.factorization q%4=1 ∧ Odd r ∧
        n=18*q*r^2 ∧ q+1 ∣ 18*r^2) ∨
      (Even (n.factorization 2) ∧ 2 ≤ n.factorization 2 ∧
       (n.factorization 2 = 2 ∨ ¬ 3 ∣ n) ∧
       1 ≤ s.card ∧ s.card ≤ n.factorization 2))

def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → q%4=1 → (18*q*r^2).factorization q%4=1 → Odd r →
    q+1 ∣ 18*r^2 → nonunitaryDivisorSum (18*q*r^2) ≠ 18*q*r^2

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p*p ∣ n) → nonunitaryDivisorSum n = n →
    let s := n.primeFactors.filter (fun p => Odd (n.factorization p))
    (∏ p ∈ s, (p+1)) ∣ n → Even (n.factorization 2) → 2 ≤ n.factorization 2 →
    (n.factorization 2 = 2 ∨ ¬ 3 ∣ n) → 1 ≤ s.card → s.card ≤ n.factorization 2 →
    ∃ k : ℕ, n=4*k ∧ Nat.Perfect k ∧ Even k

theorem main : H1 → H2 → H3 → OMA.R_mo_306760_R1.H2 := by
  intro classify once twice n hn he sq good
  obtain ⟨prod,shape⟩ := classify n hn he sq good
  rcases shape with ⟨q,r,hq,h4,hv,hr,eq,d⟩ | ⟨even,lo,exclude,nonempty,upper⟩
  · subst n
    exact (once q r hq h4 hv hr d good).elim
  · exact twice n hn he sq good prod even lo exclude nonempty upper

end OMA.R_mo_306760_R1_H2_R2

