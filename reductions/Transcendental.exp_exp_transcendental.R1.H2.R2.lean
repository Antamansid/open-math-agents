import OMAReductions.R_Transcendental_exp_exp_transcendental_R1
import Mathlib

/-! A simultaneous approximation certificate for exp(exp(1)).
The low-height test covers every nonzero polynomial of degree at most eight.
For rational representations the same enclosure gives a separate Farey
denominator bound, following the strategy of @William7743 in note 1075039.
The two unrestricted tails are still open. -/

namespace OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R2
open Polynomial

def H1 : Prop :=
  (∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ 8 → (∀ j, |P.coeff j| ≤ 10^23) →
    Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0) ∧
  (∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) * Real.exp (Real.exp 1) = p → 10^119 < q)

def H2 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 10^119 < q → (q : ℝ) * Real.exp (Real.exp 1) ≠ p

def H3 : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ m : ℤ, P.eval m ≠ 0) → (9 ≤ P.natDegree ∨ ∃ j, 10^23 < |P.coeff j|) →
    Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_Transcendental_exp_exp_transcendental_R1.H2 := by
  intro small linear high P irr deg pos noroot vanish
  rcases deg.eq_or_lt with one | two
  · have eq : P.natDegree = 1 := one.symm
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,eq] at vanish
    simp [Finset.sum_range_succ] at vanish
    rw [Polynomial.leadingCoeff,eq] at pos
    let q := (P.coeff 1).toNat
    have qp : 0 < q := by unfold q; omega
    have hq : (q : ℝ) = (P.coeff 1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg pos.le
    have h : (q : ℝ)*Real.exp (Real.exp 1) = ((-P.coeff 0 : ℤ) : ℝ) := by
      rw [hq,Int.cast_neg]
      linarith
    exact linear _ _ (small.2 _ _ qp h) h
  by_cases tail : 9 ≤ P.natDegree ∨ ∃ j, 10^23 < |P.coeff j|
  · exact high P irr two pos noroot tail vanish
  push Not at tail
  exact small.1 P irr.ne_zero (by omega) tail.2 vanish

end OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R2
