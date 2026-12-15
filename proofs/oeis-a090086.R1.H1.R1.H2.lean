import OMAReductions.R_oeis_a090086_R1_H1_R1

import Mathlib

open Finset

theorem power_gap (j : ℕ) (hj : 16 ≤ j) : 128*(j+1) < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

theorem size_bound : ∀ n : ℕ, 0 < n →
    let r := Nat.sqrt (Nat.log 2 n)
    65536 ≤ r → Nat.log 2 n + 2*r ≤ r^6 ∧ (r^64)^(2*r) < n := by
  intro n hn r hr
  constructor
  · have h : Nat.log 2 n < (r+1)*(r+1) := Nat.lt_succ_sqrt _
    have hl : r^3 ≤ r^6 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [mul_nonneg (show (0:ℕ) ≤ r^2 by omega) (show (0:ℕ) ≤ r by omega),
      Nat.mul_le_mul_right (r*r) (show 8 ≤ r by omega)]
  · have hpow : r^128 < 2^r := by
      have hj : 16 ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide) hr
      have h := (power_gap _ hj).le.trans (Nat.pow_log_le_self 2 (show r ≠ 0 by omega))
      calc
        _ < (2^(Nat.log 2 r + 1))^128 :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
        _ ≤ 2^r := by
          rw [← pow_mul, mul_comm _ 128]
          exact Nat.pow_le_pow_right (by decide) h
    calc
      _ = (r^128)^r := by rw [← pow_mul, ← pow_mul]; ring
      _ < (2^r)^r := Nat.pow_lt_pow_left hpow (by omega)
      _ ≤ n := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)).trans
          (Nat.pow_log_le_self 2 hn.ne')

theorem OMA.solution : OMA.R_oeis_a090086_R1_H1_R1.H2 := size_bound
