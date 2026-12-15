import OMAReductions.R_oeis_a353313_R1_H2_R1
import Mathlib
/-! Reduction to escape from every bounded interval, excluding small tail entries. -/
namespace OMA.R_oeis_a353313_R1_H2_R1_H1_R1
open OMA.S_oeis_a353313 Filter

def H1 : Prop := ∀ n : ℕ, ¬ Tendsto (fun j : ℕ => step^[j] n) atTop atTop →
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, n < 59049 →
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H3 : Prop := ∀ n : ℕ, n % 27 = 2 →
    (∀ i : ℕ, 59049 ≤ step^[i] n) → ¬ Tendsto (fun j : ℕ => step^[j] n) atTop atTop

theorem main : H1 → H2 → H3 → OMA.R_oeis_a353313_R1_H2_R1.H1 := by
  intro recurrent small large n hn
  by_cases h : ∀ i : ℕ, 59049 ≤ step^[i] n
  · exact recurrent n (large n hn h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact OMA.R_oeis_a353313_R1.lift n _ i rfl (small _ hi)

end OMA.R_oeis_a353313_R1_H2_R1_H1_R1
