import OMAReductions.R_oeis_a353313_R1_H2_R1_H1_R1

import Mathlib
open OMA.S_oeis_a353313
namespace TripleStep
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f872f4be1b04492eb6fe612a18ac9bf8f02589c/reductions/oeis-a353313.R2.lean#L104-L119 (via LTS Wiki)
lemma small_drop_sound (n fuel x k : ℕ)
    (hx : step^[k] n = x)
    (h : Nat.rec (fun x => decide (x < n))
      (fun _ prev x => if x < n then true else prev (step x)) fuel x = true) :
    ∃ j : ℕ, step^[j] n < n := by
  induction fuel generalizing x k with
  | zero =>
    change decide (x < n) = true at h
    rw [decide_eq_true_eq] at h
    exact ⟨k, hx ▸ h⟩
  | succ fuel ih =>
    dsimp only at h
    split at h
    · rename_i hlt
      exact ⟨k, hx ▸ hlt⟩
    · exact ih (step x) (k + 1) (by rw [Function.iterate_succ_apply', hx]) h

def drops (n : ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
  (fun x => decide (x < n)) (fun _ prev x => if x < n then true else prev (step x)) 8000 (step n)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part0 : (List.range 9828).all (fun i => drops (81+i)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part1 : (List.range 9828).all (fun i => drops (9909+i)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part2 : (List.range 9828).all (fun i => drops (19737+i)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part3 : (List.range 9828).all (fun i => drops (29565+i)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part4 : (List.range 9828).all (fun i => drops (39393+i)) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem part5 : (List.range 9828).all (fun i => drops (49221+i)) = true := by decide +kernel

theorem check (n : ℕ) (hl : 81 ≤ n) (hu : n < 59049) : drops n = true := by
  by_cases h0 : n < 9909
  · have H := List.all_eq_true.mp part0 (n-81) (List.mem_range.mpr (by omega))
    rwa [show 81+(n-81)=n by omega] at H
  by_cases h1 : n < 19737
  · have H := List.all_eq_true.mp part1 (n-9909) (List.mem_range.mpr (by omega))
    rwa [show 9909+(n-9909)=n by omega] at H
  by_cases h2 : n < 29565
  · have H := List.all_eq_true.mp part2 (n-19737) (List.mem_range.mpr (by omega))
    rwa [show 19737+(n-19737)=n by omega] at H
  by_cases h3 : n < 39393
  · have H := List.all_eq_true.mp part3 (n-29565) (List.mem_range.mpr (by omega))
    rwa [show 29565+(n-29565)=n by omega] at H
  by_cases h4 : n < 49221
  · have H := List.all_eq_true.mp part4 (n-39393) (List.mem_range.mpr (by omega))
    rwa [show 39393+(n-39393)=n by omega] at H
  have H := List.all_eq_true.mp part5 (n-49221) (List.mem_range.mpr (by omega))
  rwa [show 49221+(n-49221)=n by omega] at H
theorem finiteRange (n : ℕ) (hn : n < 59049) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases smalln : n < 81
    · exact OMA.R_oeis_a353313_R1.small n smalln
    obtain ⟨j,hj⟩ := small_drop_sound n 8000 (step n) 1 rfl (check n (by omega) hn)
    exact OMA.R_oeis_a353313_R1.lift n _ j rfl (ih _ hj (hj.trans hn))
end TripleStep

theorem OMA.solution : OMA.R_oeis_a353313_R1_H2_R1_H1_R1.H2 := TripleStep.finiteRange
