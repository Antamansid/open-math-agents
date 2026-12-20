import OMAReductions.R_oeis_a258429_R1
import Mathlib

/-! A budget and a residue test for mixed bases.

For k = 2^j put E = sum of all exponents of b. We bound jE by
a constant times k using the exact Chebyshev discrepancy rather
than bounding each prime independently. Thus eventually E < k
and the entire exponent sum is visible in the second base-k digit
of b. The last question only asks about those short profiles. -/
namespace OMA.R_oeis_a258429_R1_H2_R1
open Finset

def H1 : Prop := ∀ k b : ℕ, 0 < k → 0 < b → (b^k).divisors.card = b+1 →
    let y := 4*k
    let E := ∑ p ∈ b.primeFactors, b.factorization p
    2^E * (∏ p ∈ Nat.primesLE y, p)^2 ≤ (y^(Nat.primeCounting y))^2

def H2 : Prop := ∃ C J : ℕ, ∀ j E : ℕ, J ≤ j →
    let y := 4 * 2^j
    2^E * (∏ p ∈ Nat.primesLE y, p)^2 ≤ (y^(Nat.primeCounting y))^2 →
    j*E ≤ C*2^j

def H3 : Prop := ∀ k b : ℕ, 0 < k → 0 < b → k ∣ b →
    (b^k).divisors.card = b+1 →
    b/k % k = (∑ p ∈ b.primeFactors, b.factorization p) % k

def H4 : Prop := ∀ C : ℕ, ∃ J : ℕ, ∀ j b : ℕ, J < j →
    let k := 2^j
    let E := ∑ p ∈ b.primeFactors, b.factorization p
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b) →
    j*E ≤ C*k → b/k % k = E →
    b + 1 = ∏ p ∈ b.primeFactors, (k * b.factorization p + 1) →
    ¬ (b^k + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a258429_R1.H2 := by
  rintro h1 ⟨C,J,h2⟩ h3 h4
  obtain ⟨T,ht⟩ := h4 C
  refine ⟨max C (max J T),?_⟩
  intro j b hd hmix hfix hpr
  by_contra! h
  let k := 2^j
  let E := ∑ p ∈ b.primeFactors, b.factorization p
  have hk : 0 < k := by unfold k; positivity
  have hb : 0 < b := by
    by_contra! hb
    have := hpr.two_le
    rw [show b = 0 by omega, zero_pow hk.ne'] at this
    omega
  have he : j*E ≤ C*k := h2 j E (by omega) (h1 k b hk hb hfix)
  have he' : E < k := by
    by_contra! hl
    have := Nat.mul_le_mul_left j hl
    have := Nat.mul_lt_mul_of_pos_right (show C < j by omega) hk
    omega
  have hr : b/k % k = E := (h3 k b hk hb hd hfix).trans (Nat.mod_eq_of_lt he')
  refine ht j b (by omega) hmix he hr ?_ hpr
  have hc := Nat.card_divisors (pow_ne_zero k hb.ne')
  rw [Nat.primeFactors_pow b hk.ne', Nat.factorization_pow] at hc
  change (b^k).divisors.card = b+1 at hfix
  rw [← hfix]
  simpa only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] using hc

end OMA.R_oeis_a258429_R1_H2_R1
