import OMAReductions.R_opg_complexity_of_square_root_sum_R1_H1_R2
import Mathlib

namespace RadicalInput
open OMA.S_opg_complexity_of_square_root_sum
open Computability
theorem pos_bound (n : PosNum) : (n : ℕ) < 2^(encodePosNum n).length := by
  induction n with
  | one => decide
  | bit0 m ih => simp [encodePosNum, pow_succ]; omega
  | bit1 m ih => simp [encodePosNum, pow_succ]; omega
theorem num_bound (n : Num) : (n : ℕ) < 2^(encodeNum n).length := by
  cases n with
  | zero => decide
  | pos n => exact pos_bound n
theorem encoded (n : ℕ) : n < 2^(encodeNat n).length := by
  simpa [encodeNat] using num_bound n

theorem number (n : ℕ) : 1 + (n : ℝ) ≤ (2:ℝ)^(encodeNumber n).length := by
  have h : 1+n ≤ 2^(encodeNat n).length := by have := encoded n; omega
  have hl : (encodeNat n).length ≤ (encodeNumber n).length := by simp [encodeNumber]
  exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hl)

theorem tail (A : List ℕ) :
    1 + (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≤ (2:ℝ)^(A.flatMap encodeNumber).length := by
  induction A with
  | nil => simp
  | cons n A ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, pow_add]
    have hs : Real.sqrt n ≤ (n:ℝ) := by
      have ht : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      exact (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ht⟩)
    have h := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (2:ℝ)^(encodeNumber n).length)
    have hz : 0 ≤ (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum := List.sum_nonneg (fun a ha => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
      exact Real.sqrt_nonneg _)
    have hp := mul_le_mul_of_nonneg_right (number n) (add_nonneg zero_le_one hz)
    exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg n) hz]) (hp.trans h)

theorem input : ∀ (N : ℕ) (A : List ℕ),
    1 + ((N : ℝ) + (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum) ≤
      (2 : ℝ)^(encodeInstance (N,A)).length := by
  intro N A
  simp only [encodeInstance,List.length_append,pow_add]
  have h := mul_le_mul_of_nonneg_left (tail A) (by positivity : 0 ≤ (2:ℝ)^(encodeNumber N).length)
  have hz : 0 ≤ (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum := List.sum_nonneg (fun a ha => by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact Real.sqrt_nonneg _)
  have hp := mul_le_mul_of_nonneg_right (number N) (add_nonneg zero_le_one hz)
  exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg N) hz]) (hp.trans h)

end RadicalInput

theorem OMA.solution : OMA.R_opg_complexity_of_square_root_sum_R1_H1_R2.H2 :=
  RadicalInput.input
