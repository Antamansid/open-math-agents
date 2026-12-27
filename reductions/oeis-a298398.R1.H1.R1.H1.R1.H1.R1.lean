import OMAReductions.R_oeis_a298398_R1_H1_R1_H1_R1
import Mathlib

/-! A single-polynomial approach to the prime-value child of A298398.
Unlike simultaneous primality in the original problem, this step only
needs one prime value. The algebraic and finite local conditions can
be checked uniformly, without the exponent cutoff. -/

namespace OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H1_R1

open Polynomial

/-- The normalized affine cyclotomic polynomial exists integrally and
has values above one avoiding every prescribed finite initial prime list. -/
def H1 : Prop :=
  ∀ a t : ℕ, 0 < t → ∃ P : ℤ[X],
    P * 2 = (C (2*(t:ℤ)) * X + 1)^(2^(a+1)) + 1 ∧
    P.eval 0 = 1 ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
    ∀ B : ℕ, ∃ j : ℕ, B < j ∧ 1 < P.eval (j:ℤ) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬ (p:ℤ) ∣ P.eval (j:ℤ)

/-- The remaining Bunyakovsky input is restricted to this affine family.
No assertion about other irreducible polynomials or infinitely many
prime values is required. -/
def H2 : Prop :=
  ∀ a t : ℕ, a ≤ 300 → Odd t → t.Prime → ∀ P : ℤ[X],
    P * 2 = (C (2*(t:ℤ)) * X + 1)^(2^(a+1)) + 1 →
    P.eval 0 = 1 → Irreducible (P.map (Int.castRingHom ℚ)) →
    (∀ B : ℕ, ∃ j : ℕ, B < j ∧ 1 < P.eval (j:ℤ) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬ (p:ℤ) ∣ P.eval (j:ℤ)) →
    ∃ j : ℕ, 0 < j ∧ (P.eval (j:ℤ)).toNat.Prime

theorem main : H1 → H2 → OMA.R_oeis_a298398_R1_H1_R1_H1_R1.H1 := by
  intro liftF primeValue a t ha ht htp
  obtain ⟨P,idP,one,irr,sieve⟩ := liftF a t htp.pos
  obtain ⟨j,hj,hp⟩ := primeValue a t ha ht htp P idP one irr sieve
  let b := 2*t*j + 1
  have eq : (P.eval (j:ℤ)) * 2 = (b:ℤ)^(2^(a+1)) + 1 := by
    have := congrArg (Polynomial.eval (j:ℤ)) idP
    simpa [b] using this
  have val : (P.eval (j:ℤ)).toNat * 2 = b^(2^(a+1)) + 1 := by
    have pos : 0 ≤ P.eval (j:ℤ) := by
      have : 0 ≤ (b:ℤ)^(2^(a+1)) := by positivity
      omega
    exact_mod_cast (show (((P.eval (j:ℤ)).toNat : ℤ) * 2 = (b:ℤ)^(2^(a+1)) + 1) by
      rwa [Int.toNat_of_nonneg pos])
  refine ⟨b, ⟨t*j,by unfold b; ring⟩, ?_, ?_, ?_⟩
  · have := Nat.mul_pos htp.pos hj
    unfold b
    rw [mul_assoc]
    omega
  · rw [show b = 1+t*(2*j) by unfold b; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htp.one_lt]
  · rwa [← val, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H1_R1
