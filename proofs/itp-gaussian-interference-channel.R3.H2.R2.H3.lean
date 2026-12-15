import OMAReductions.R_itp_gaussian_interference_channel_R3_H2_R2

import Mathlib

/-! Integer separating inequalities and exponential message counts. -/
namespace GridConverse
theorem growth : ∀ (A B K n : ℕ) (r t : ℝ), A+B ≤ n → (K:ℝ)+2 ≤ (A:ℝ)*r + (B:ℝ)*t →
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    0 < M ∧ 0 < N ∧ 2^(n*(K+1)) ≤ M^A*N^B := by
  intro A B K n r t large margin M N
  have pm : 1 ≤ M := Nat.le_max_left _ _
  have pn : 1 ≤ N := Nat.le_max_left _ _
  refine ⟨pm,pn,?_⟩
  have two (x : ℝ) (d : ℕ) (u : 1 ≤ d) (v : ⌊x⌋₊ ≤ d) : x ≤ 2*(d:ℝ) := by
    have H : (1:ℝ) ≤ d := by exact_mod_cast u
    have J : (⌊x⌋₊:ℝ) ≤ d := by exact_mod_cast v
    linarith [Nat.lt_floor_add_one x]
  have mr := two ((2:ℝ)^((n:ℝ)*r)) M pm (Nat.le_max_right _ _)
  have nt := two ((2:ℝ)^((n:ℝ)*t)) N pn (Nat.le_max_right _ _)
  have le : (A:ℝ)+B ≤ n := by exact_mod_cast large
  have ex : (↑(n*(K+1)+(A+B):ℕ):ℝ) ≤ (n:ℝ)*r*A + (n:ℝ)*t*B := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left margin (Nat.cast_nonneg n)]
  have big : (2:ℝ)^(n*(K+1)+(A+B)) ≤ (2*M:ℝ)^A * (2*N:ℝ)^B := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ex).trans ?_
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
  have c : (2:ℕ)^(n*(K+1)+(A+B)) ≤ (2*M)^A * (2*N)^B := by exact_mod_cast big
  rw [pow_add,mul_pow,mul_pow,show 2^A * M^A * (2^B * N^B) =
    M^A * N^B * 2^(A+B) by rw [pow_add];ring] at c
  exact Nat.le_of_mul_le_mul_right c (by positivity)

end GridConverse

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R3_H2_R2.H3 := GridConverse.growth
