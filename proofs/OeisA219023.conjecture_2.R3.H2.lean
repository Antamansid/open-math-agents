import OMAReductions.R_OeisA219023_conjecture_2_R3

import Mathlib

/-! A lower envelope for the three-form sieve over the displacement from n. -/
namespace SquareShifts
open Finset
noncomputable def V (n p : ℕ) : ℝ :=
  if p.Prime then 1 - (if p=2 ∨ p ∣ n then (1:ℝ) else if p ∣ n^2-1 then 2 else 3)/p else 1

noncomputable def g (p : ℕ) : ℝ := if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1

theorem gpos (p : ℕ) : 0 ≤ g p := by
  unfold g
  split
  next h =>
    have : (5:ℝ) ≤ p := by exact_mod_cast h.1
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  norm_num

theorem localProduct : ∀ n : ℕ, 3512 < n →
    (∏ p ∈ range (n+1), (if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1)) ≤ 6 * (∏ p ∈ (range (n+1)).filter Nat.Prime,
        (1 - (if p=2 ∨ p ∣ n then (1:ℝ) else if p ∣ n^2-1 then 2 else 3)/p)) := by
  intro n hn
  have sub : ∀ p : ℕ, 4 ≤ p → g p ≤ V n p := by
    intro p hp
    by_cases four : p = 4
    · subst p;norm_num [g,V]
    have five : 5 ≤ p := by omega
    unfold g V
    simp only [five,true_and]
    split
    · apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      split_ifs <;> norm_num
    exact le_rfl
  have two : (1:ℝ)/2 ≤ V n 2 := by
    norm_num [V]
  have three : (1:ℝ)/3 ≤ V n 3 := by
    by_cases h : 3 ∣ n
    · norm_num [V,h]
    have h' : 3 ∣ n^2-1 := by
      have : n%3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
      rw [show n^2-1 = (n-1)*(n+1) by
        obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
        rw [hm,add_comm 1 m, Nat.add_sub_cancel, add_sq]
        simp only [one_pow,Nat.add_sub_cancel]
        ring]
      rcases (show 3 ∣ n-1 ∨ 3 ∣ n+1 by omega) with l|r
      · exact dvd_mul_of_dvd_left l _
      exact dvd_mul_of_dvd_right r _
    norm_num [V,h,h']
  have H (k : ℕ) (hk : 4 ≤ k) :
      (∏ i ∈ range k, g i) ≤ 6 * ∏ i ∈ range k, V n i := by
    induction k,hk using Nat.le_induction with
    | base =>
      norm_num [prod_range_succ,g,show V n 0 = 1 by simp [V],show V n 1 = 1 by norm_num [V]]
      nlinarith
    | succ k hk ih =>
      rw [prod_range_succ,prod_range_succ,← mul_assoc]
      exact mul_le_mul ih (sub k hk) (gpos k) ((prod_nonneg fun i _ => gpos i).trans ih)
  rw [prod_filter]
  exact H (n+1) (by omega)

end SquareShifts

theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R3.H2 := SquareShifts.localProduct
