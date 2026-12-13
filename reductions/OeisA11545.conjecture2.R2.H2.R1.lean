import OMAReductions.R_OeisA11545_conjecture2_R2
import Mathlib

/-! Block certificates for the first 32768 decimal scales. Thereafter
each rational must be tested only at its first proper decimal grid. -/
namespace OMA.R_OeisA11545_conjecture2_R2_H2_R1
open Real

def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n ≤ 32768 → ∀ r : ℚ, r.den ∣ 10^n →
    π < (r:ℝ) → (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r:ℝ) - π

def H2 : Prop :=
  ∀ (j : ℕ), 32768 ≤ j → ∀ r : ℚ,
    r.den ∣ 10^(j+1) → r.den < 10^(j+1) →
    (r.den ∣ 10^j → r.den = 10^j) →
    (∃ i, r = Real.convergent π i) → π < (r:ℝ) →
    (11 / 10 : ℝ) / ((10 : ℝ)^(j+1))^2 ≤ (r:ℝ) - π

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R2.H2 := by
  intro initial tail n
  induction n with
  | zero =>
    intro r hd lt
    have := r.den_pos
    rw [pow_zero] at lt
    omega
  | succ j ih =>
    intro r hd lt conv above
    by_cases small : j+1 ≤ 32768
    · exact initial (j+1) (by omega) small r hd above
    by_cases prev : r.den ∣ 10^j ∧ r.den < 10^j
    · apply le_trans _ (ih r prev.1 prev.2 conv above)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      gcongr <;> norm_num
    apply tail j (by omega) r hd lt _ conv above
    intro d
    exact le_antisymm (Nat.le_of_dvd (by positivity) d)
      (le_of_not_gt fun t => prev ⟨d,t⟩)

end OMA.R_OeisA11545_conjecture2_R2_H2_R1
