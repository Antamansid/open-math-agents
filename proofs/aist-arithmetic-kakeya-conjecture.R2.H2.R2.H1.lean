import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2

import Mathlib

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture
open Finset
theorem collisionBound : ∀ (n k : ℕ), 0 < k → ∀ (r : Fin k → ℚ), Function.Injective r →
    ∀ (w x y : Fin n → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    let P := fun i j => x j + (r i : ℝ) * y j
    let d := fun j => x j - y j
    (∀ a : Fin n,
      (∑ i : Fin k, ∑ b : Fin n, if P i b = P i a then w b else 0) ≤
      1 + ((k:ℝ)-1) * ∑ b : Fin n, if d b = d a then w b else 0) := by
  intro n k hk r hr w x y hw hm P d a
  have one (b : Fin n) : (∑ i, if P i b = P i a then w b else 0) ≤
      w b + ((k:ℝ)-1) * (if d b = d a then w b else 0) := by
    by_cases h : d b = d a
    · rw [if_pos h]
      calc
        _ ≤ ∑ _i : Fin k, w b := sum_le_sum fun i _ => by split <;> simp [hw]
        _ = _ := by simp; ring
    rw [if_neg h,mul_zero,add_zero]
    by_cases he : ∃ i, P i b = P i a
    · obtain ⟨i,hi⟩ := he
      have uniq (j : Fin k) (hj : P j b = P j a) : j = i := by
        dsimp [P] at hi hj
        have hc : ((r j:ℝ)-(r i:ℝ))*(y b-y a) = 0 := by linear_combination hj - hi
        rcases mul_eq_zero.mp hc with heq | hy
        · exact hr (by exact_mod_cast sub_eq_zero.mp heq)
        · apply (h _).elim
          dsimp [d]
          linear_combination hi - ((r i:ℝ)+1)*hy
      rw [sum_eq_single i (fun j _ hji => if_neg (fun hj => hji (uniq j hj)))
        (by simp),if_pos hi]
    · push Not at he
      simpa [he] using hw b
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun b _ => one b))
  rw [sum_add_distrib,hm,← mul_sum]

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2.H1 := collisionBound
