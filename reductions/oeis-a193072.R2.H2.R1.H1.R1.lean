import OMAReductions.R_oeis_a193072_R2_H2_R1

/-!
On the three supported primes put an arrow x to y when the order
of x modulo y is a nontrivial divisor of the length at x.
First show each vertex receives an arrow. Then rule out a bidirectional
star, leaving a directed triangle with two full orders.
-/

namespace OMA.R_oeis_a193072_R2_H2_R1_H1_R1

open OMA.S_oeis_a193072 ArithmeticFunction Finset

/-- No missing incoming order under the closure assumption. -/
def H1 : Prop :=
  ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2) →
    ∀ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors,
      1 < orderOf (b:ZMod a) ∧ orderOf (b:ZMod a) ∣ 2*N.factorization b+1

/-- For three supported primes the incoming condition forces a directed triangle. -/
def H2 : Prop :=
  ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2) →
    (∀ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors,
      1 < orderOf (b:ZMod a) ∧ orderOf (b:ZMod a) ∣ 2*N.factorization b+1) →
    ∃ a b c : ℕ, N.primeFactors = {a,b,c} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      orderOf (a:ZMod b) = 2*N.factorization a+1 ∧
      1 < orderOf (b:ZMod c) ∧ orderOf (b:ZMod c) ∣ 2*N.factorization b+1 ∧
      orderOf (c:ZMod a) = 2*N.factorization c+1

/-- The residual case of a cyclic ordering of the three primes. -/
def H3 : Prop :=
  ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∃ p ∈ N.primeFactors, p % 4 ≠ 3) →
    (∀ p ∈ N.primeFactors, (2*N.factorization p+1).divisors.card ≤ 3) →
    (∀ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors,
      orderOf (p : ZMod q) = 2*N.factorization p+1) →
    (∃ a b c : ℕ, N.primeFactors = {a,b,c} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      orderOf (a:ZMod b) = 2*N.factorization a+1 ∧
      1 < orderOf (b:ZMod c) ∧ orderOf (b:ZMod c) ∣ 2*N.factorization b+1 ∧
      orderOf (c:ZMod a) = 2*N.factorization c+1) →
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a193072_R2_H2_R1.H1 := by
  intro hi ht hcy N hN hcard hm hd ho
  by_contra! hclosed
  obtain ⟨r,hr,hdiv,hn⟩ :=
    hcy N hN hcard hm hd ho (ht N hN hcard hclosed (hi N hN hcard hclosed))
  exact hn (hclosed r hr hdiv)

end OMA.R_oeis_a193072_R2_H2_R1_H1_R1
