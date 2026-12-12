import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1

/-! Local Frobenius tests for all prime powers dividing n.
Use the automorphism on r-th roots induced by n. Raising to n removes
the defect of Frobenius at every prime-power precision dividing n.
Counting roots of two derivatives of rising factorials gives a quadratic size obstruction.
At the two specific primes 11 and 1006003 a finite certificate leaves only r=3. -/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1

/-- Replace the exponent n by p modulo each prime power dividing n. -/
def H1 : Prop :=
  ∀ (n r p e : ℕ), 2 ≤ r → n.gcd r = 1 → p.Prime → p^e ∣ n →
    let R := Polynomial (ZMod (n))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    let R := Polynomial (ZMod (p^e))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ p) = Ideal.Quotient.mk I (X ^ p - 1) ∧
    Ideal.Quotient.mk I ((X + 2) ^ p) = Ideal.Quotient.mk I (X ^ p + 2)

/-- The first congruence at precision two forces a quadratic size bound via two derivative root counts. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → 2 ≤ r →
    let R := Polynomial (ZMod (p^2))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ p) = Ideal.Quotient.mk I (X ^ p - 1) → 2*r < p ∧ r ≤ 2*((p-1)/r) ∧ r^2 < 2*p ∧ ((p=11 ∨ p=1006003) → r=3)

/-- Remaining non-squarefree case with a simultaneous local sieve. -/
def H3 : Prop :=
  ∀ (n r : ℕ), n > 1 → 2 ≤ r → n.gcd r = 1 → ¬ n.Prime → ¬ 4 ∣ n →
    (3 : ZMod n)^n = 3 → (∃ p : ℕ, p.Prime ∧ p^2 ∣ n) →
    let R := Polynomial (ZMod (n))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (∀ p : ℕ, p.Prime → p^2 ∣ n → p ≠ 3 ∧ (3 : ZMod (p^2))^(p-1) = 1 ∧ 2*r < p ∧ r ≤ 2*((p-1)/r) ∧ r^2 < 2*p ∧ ((p=11 ∨ p=1006003) → r=3)) →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → p^e ∣ n →
      let R := Polynomial (ZMod (p^e))
      let X : R := Polynomial.X
      let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
      Ideal.Quotient.mk I ((X - 1) ^ p) = Ideal.Quotient.mk I (X ^ p - 1) ∧
      Ideal.Quotient.mk I ((X + 2) ^ p) = Ideal.Quotient.mk I (X ^ p + 2)) →
    (n^2 : ZMod r) = 1

theorem main : H1 → H2 → H3 →
    OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1.H2 := by
  intro lift bound remain n r p hn hr cop cmp nf base hp _ sq _
  dsimp only
  intro a b all
  apply remain n r hn hr cop cmp nf base ⟨p,hp,sq⟩ a b
  · intro q hq h
    obtain ⟨ne,w⟩ := all q hq h
    exact ⟨ne,w,bound q r hq hr (lift n r q 2 hr cop hq h a b).1⟩
  · intro q e hq _ h
    exact lift n r q e hr cop hq h a b

end OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1

