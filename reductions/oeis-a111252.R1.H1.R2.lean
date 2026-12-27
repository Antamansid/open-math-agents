import OMAReductions.R_oeis_a111252_R1
import Mathlib

/-! A Chebyshev criterion between consecutive squares. Each composite
prime power can be charged to an odd prime dividing its exponent, with
no reuse of the same charge. This leaves a sum over odd primes only. -/

namespace OMA.R_oeis_a111252_R1_H1_R2

open Chebyshev Finset

/-- Uniform error estimate, with no requirement on the width. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let U : ℕ := k^2+2*k
    psi U - psi (↑(k^2) : ℝ) ≤ theta U - theta (↑(k^2) : ℝ) +
      ∑ d ∈ Icc 3 (Nat.log 2 U) with d.Prime, Real.log U / d

/-- Remaining lower bound for the prime-width subfamily. -/
def H2 : Prop :=
  ∀ k : ℕ, k%3 = 0 → (2*k+1).Prime →
    let U : ℕ := k^2+2*k
    (∑ d ∈ Icc 3 (Nat.log 2 U) with d.Prime, Real.log U / d) <
      psi U - psi (↑(k^2) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1.H1 := by
  intro err growth k h3 prime
  have kp : 1 ≤ k := by have := prime.two_le; omega
  let U : ℕ := k^2 + 2*k
  have gt := (growth k h3 prime).trans_le (err k kp)
  have increase : theta (↑(k^2) : ℝ) < theta U :=
    sub_pos.mp (lt_of_add_lt_add_right ((zero_add _).trans_lt gt))
  by_contra miss
  apply increase.ne'
  unfold theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [mem_filter,mem_Ioc]
  have upper : U+1 = (k+1)^2 := by unfold U; ring
  exact ⟨fun ⟨⟨hp,hu⟩,pr⟩ =>
    ⟨⟨hp,le_of_not_gt fun hl => miss ⟨p,pr,hl,by omega⟩⟩,pr⟩,
    fun ⟨⟨hp,hu⟩,pr⟩ => ⟨⟨hp,hu.trans (Nat.le_add_right _ _)⟩,pr⟩⟩

end OMA.R_oeis_a111252_R1_H1_R2
