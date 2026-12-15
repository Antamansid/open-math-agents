import OMAReductions.R_OeisA237720_conjecture_1_R1_H2_R2

import Mathlib

/-! The integer exponent 21/34 satisfies 21*(21+34) = 34²-1. -/
namespace PrimeSteps
theorem power (x q y : ℕ) (large : 1000 ≤ x) (le : q ≤ x)
    (bound : (x-q)^34 ≤ x^21) (size : y+q^2 ≤ (x+1)^2+1) :
    9*x ≤ 10*q ∧ y^21 ≤ (2*q)^34 := by
  let D := max 8 (x-q)
  have f : D^34 ≤ x^21 := by
    unfold D
    rcases le_total 8 (x-q) with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    exact (by decide : (8:ℕ)^34 ≤ 1000^21).trans (Nat.pow_le_pow_left large _)
  have d8 : 8 ≤ D := le_max_left _ _
  have dx : x ≤ q+D := by have : x-q ≤ D := le_max_right _ _;omega
  have sm : 10*D ≤ x := by
    apply le_of_pow_le_pow_left₀ (n := 34) (by decide) (Nat.zero_le _)
    rw [mul_pow]
    calc
      _ ≤ x^13*x^21 := Nat.mul_le_mul
        ((by decide : (10:ℕ)^34 ≤ 1000^13).trans (Nat.pow_le_pow_left large _)) f
      _ = _ := by rw [← pow_add]
  have low : 9*x ≤ 10*q := by omega
  have step : D^21 ≤ x^13 := by
    apply le_of_pow_le_pow_left₀ (n := 34) (by decide) (Nat.zero_le _)
    rw [← pow_mul, mul_comm 21 34, pow_mul, ← pow_mul  _ 13 34]
    have V := Nat.pow_le_pow_left f 21
    rw [← pow_mul x 21 21] at V
    exact V.trans (Nat.pow_le_pow_right (show 0 < x by omega) (by decide : 21*21 ≤ 13*34))
  have g : 2*y ≤ 5*x*D := by
    have H := Nat.mul_le_mul_right (x+q) dx
    have I := Nat.mul_le_mul_left D le
    have J := Nat.mul_le_mul_left x d8
    nlinarith
  refine ⟨low,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^34*2^21 by positivity)
  calc
    _ = 5^34*(2*y)^21 := by rw [mul_pow,mul_assoc]
    _ ≤ 5^34*(5*x*D)^21 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)
    _ = 5^55*x^21*D^21 := by rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← pow_add]
    _ ≤ 5^55*x^21*x^13 := Nat.mul_le_mul_left _ step
    _ = 5^55*x^34 := by rw [mul_assoc,← pow_add]
    _ ≤ 2^21*9^34*x^34 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^21*(9*x)^34 := by rw [mul_pow 9 x, mul_assoc]
    _ ≤ 2^21*(10*q)^34 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = _ := by rw [show 10*q = 5*(2*q) by omega,mul_pow 5,← mul_assoc,mul_comm (2^21) (5^34)]

theorem transfer : ∀ n x p q : ℕ, 4000 < n → x^2 ≤ n-2 → n-2 < (x+1)^2 →
    q ≤ x → (x-q)^34 ≤ x^21 →
    (x < 1000 → 4*x ≤ 5*q ∧ 59 ≤ q ∧ (n-q^2)-p ≤ 113) →
    p ≤ n-q^2 → ((n-q^2)-p)^34 ≤ (n-q^2)^21 →
    p ≤ (n+1)/2 ∧ Nat.sqrt (n-p) = q := by
  intro n x p q big lo hi le gap small hp gp
  have bot : 63 ≤ x := by by_contra! h;nlinarith [show 3999 ≤ n-2 by omega]
  have top : n ≤ (x+1)^2+1 := by omega
  have z : q^2 ≤ n := (Nat.pow_le_pow_left le 2).trans (lo.trans (Nat.sub_le n 2))
  have y : n-q^2+q^2 ≤ (x+1)^2+1 := by omega
  have B : 4*x ≤ 5*q ∧ n-q^2-p ≤ 2*q := by
    by_cases h : x < 1000
    · obtain ⟨a,b,c⟩ := small h
      omega
    obtain ⟨a,b⟩ := power x q (n-q^2) (by omega) le gap y
    exact ⟨by omega,le_of_pow_le_pow_left₀ (n := 34) (by decide) (Nat.zero_le _) (gp.trans b)⟩
  have L := Nat.pow_le_pow_left B.1 2
  have : n ≤ 2*q^2 := by nlinarith
  refine ⟨by omega,le_antisymm ?_ (Nat.le_sqrt'.mpr (by omega))⟩
  apply Nat.le_of_lt_succ
  rw [Nat.sqrt_lt]
  nlinarith [show n-p ≤ q^2+2*q by omega]

end PrimeSteps

theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R1_H2_R2.H2 := PrimeSteps.transfer
