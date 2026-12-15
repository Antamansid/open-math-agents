import OMAReductions.R_mo_278309_R1_H2_R1

import Mathlib

/-! Estimates for sums of two squares on a short diagonal box. -/
namespace DiagonalBox
open Finset
theorem separated : ∀ n h : ℕ, 0 < h → (8*h)^3 ≤ n →
    ∀ k : ℕ, 3 ≤ k → ∀ p q : ℕ, 2*n^2 ≤ p^k → q^k ≤ 2*(n+h)^2 → q ≤ p := by
  intro n h hh hn k hk p q lo hi
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  rw [add_comm 1 e] at hk lo hi
  have he : 2 ≤ e := by omega
  have nh : 8*h ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hn
  have pp : 0 < p := by
    by_contra! h
    rw [show p = 0 by omega,zero_pow (by omega)] at lo
    nlinarith
  have high : 8*h*n ≤ p^e := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    calc
      (8*h*n)^3 = (8*h)^3*n^3 := mul_pow _ _ _
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn
      _ = (n^2)^2 := by ring
      _ ≤ (p^(e+1))^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul]
        exact Nat.pow_le_pow_right pp (by omega)
  by_contra! pq
  have le : (p+1)*p^e ≤ q^(e+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul pq (Nat.pow_le_pow_left pq.le _)
  rw [pow_succ' p e] at lo
  nlinarith

end DiagonalBox

theorem OMA.solution : OMA.R_mo_278309_R1_H2_R1.H2 := DiagonalBox.separated
