import OMAReductions.R_oeis_a387889_R1_H4_R1
import Mathlib

/-!
The finite statement excludes all odd perfect powers separated by eight,
even without a consecutiveness condition. The tail retains the original
gap condition.
-/

namespace OMA.R_oeis_a387889_R1_H4_R1_H2_R1

open OMA.S_oeis_a387889

def H1 : Prop :=
  ∀ s : ℕ, 121 < s → s+8 ≤ 10^20 →
    Odd s → Odd (s+8) → PerfectPower s → PerfectPower (s+8) → False

def H2 : Prop :=
  ∀ s : ℕ, 10^20 < s+8 → GapAt s 8 → (¬ IsSquare s ∨ ¬ IsSquare (s+8)) → False

theorem main : H1 → H2 → OMA.R_oeis_a387889_R1_H4_R1.H2 := by
  intro small tail s hs h ho
  by_cases hu : s+8 ≤ 10^20
  · exact small s hs hu h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
  exact tail s (by omega) h ho

end OMA.R_oeis_a387889_R1_H4_R1_H2_R1
