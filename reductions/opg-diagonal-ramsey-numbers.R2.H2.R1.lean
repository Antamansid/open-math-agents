import OMAReductions.R_opg_diagonal_ramsey_numbers_R2
import Mathlib

/-!
It is enough to have one tripling estimate in each short forward window.
The graph recursion gives a polynomial consecutive ratio, so crossing a gap
costs at most the length of the gap times a single logarithm.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R2_H2_R1
open Filter OMA.S_opg_diagonal_ramsey_numbers

def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ m → m ≤ 2*n →
    0 < diagonalRamsey n ∧
    diagonalRamsey (3*n) ≤ diagonalRamsey (3*m) ∧
    diagonalRamsey m ≤ (4*n)^(m-n) * diagonalRamsey n

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, n ≤ m ∧ m ≤ 2*n ∧ ((m-n:ℕ):ℝ)*Real.log (4*(n:ℝ)) ≤ Real.sqrt n ∧
      Real.log (diagonalRamsey (3*m) : ℝ) ≤
        3*Real.log (diagonalRamsey m : ℝ) + C*Real.sqrt m

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R2.H2 := by
  rintro bounds ⟨C,hC,h⟩
  refine ⟨3+2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n he hn
  obtain ⟨m,ha,hb,hgap,hm⟩ := he
  obtain ⟨pn,h3,hsize⟩ := bounds n m hn ha hb
  have pm := (bounds m m (by omega) le_rfl (by omega)).1
  have p3 := (bounds (3*n) (3*n) (by omega) le_rfl (by omega)).1
  have hlog : Real.log (diagonalRamsey m : ℝ) ≤
      ((m-n:ℕ):ℝ)*Real.log (4*(n:ℝ)) + Real.log (diagonalRamsey n : ℝ) := by
    have hh := Real.log_le_log (show (0:ℝ) < diagonalRamsey m by exact_mod_cast pm)
      (Nat.cast_le (α := ℝ) |>.mpr hsize)
    push_cast at hh
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  have hs : Real.sqrt m ≤ 2*Real.sqrt n := by
    have hh : (m:ℝ) ≤ 2*n := by exact_mod_cast hb
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m),Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sqrt_nonneg (n:ℝ)]
  apply (Real.log_le_log (show (0:ℝ) < diagonalRamsey (3*n) by exact_mod_cast p3)
    (Nat.cast_le (α := ℝ) |>.mpr h3)).trans
  linarith [mul_le_mul_of_nonneg_left hs hC]

end OMA.R_opg_diagonal_ramsey_numbers_R2_H2_R1
