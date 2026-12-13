import OMAReductions.R_oeis_a332887_R1_H2_R1
import Mathlib

/-! Sliding windows with a doubling in a positive nondecreasing sequence. -/
namespace WindowCount
open Finset

theorem jump_budget (f : ℕ → ℕ) (hm : Monotone f) (hp : ∀ n, 0 < f n) (X H : ℕ) :
    (((range X).filter (fun n => 2 * f (n-H) ≤ f n)).card : ℝ) * Real.log 2 ≤
      H * Real.log (f X) := by
  let g := fun n : ℕ => Real.log (f (n-H))
  have hg : Monotone g := by
    intro i j h
    exact Real.log_le_log (by exact_mod_cast hp _) (by exact_mod_cast hm (Nat.sub_le_sub_right h H))
  have ha (n : ℕ) : g (H+n) = Real.log (f n) := by simp [g]
  have hb (n : ℕ) : 0 ≤ g n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ f (n-H) from hp _))
  let D := (range X).filter fun n => 2 * f (n-H) ≤ f n
  calc
    _ = ∑ _n ∈ D, Real.log 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ D, (g (H+n) - g n) := by
      apply sum_le_sum
      intro n hn
      have hh := (mem_filter.mp hn).2
      have hu : (2:ℝ) * f (n-H) ≤ f n := by exact_mod_cast hh
      have hy : (0:ℝ) < f (n-H) := by exact_mod_cast hp _
      have hx := Real.log_le_log (by positivity) hu
      rw [Real.log_mul (by norm_num) hy.ne'] at hx
      rw [ha,le_sub_iff_add_le]
      exact hx
    _ ≤ ∑ n ∈ range X, (g (H+n) - g n) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
        sub_nonneg.mpr (hg (Nat.le_add_left _ _))
    _ = ∑ i ∈ range H, (g (X+i) - g i) := by
      have he := sum_range_add g H X
      rw [add_comm H X, sum_range_add] at he
      rw [sum_sub_distrib,sum_sub_distrib]
      linarith
    _ ≤ ∑ _i ∈ range H, Real.log (f X) := by
      apply sum_le_sum
      intro i hi
      have h := hg (show X+i ≤ H+X by have := mem_range.mp hi; omega)
      rw [ha] at h
      exact (sub_le_self _ (hb i)).trans h
    _ = _ := by simp

theorem jumps :
  ∀ f : ℕ → ℕ, Monotone f → (∀ n, 0 < f n) →
    ∀ X H : ℕ, 0 < X → Real.log (f X) ≤ 371/100 * Real.log 2 * Real.sqrt X →
    (((range X).filter (fun n => 2 * f (n-H) ≤ f n)).card : ℝ) ≤
      371/100 * H * Real.sqrt X := by
  intro f hm hp X H _ h
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  exact (jump_budget f hm hp X H).trans
    ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)).trans_eq (by ring))

end WindowCount

theorem OMA.solution : OMA.R_oeis_a332887_R1_H2_R1.H2 := WindowCount.jumps
