import OMAReductions.R_Grimm_grimm_conjecture_weak_R1
import Mathlib

/-!
Shared bands of divisor certificates, removing k through 28.
The small range does not require the binary logarithm restriction or
a separate upper bound on the initial point.
-/
namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R3

def H1 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → k ≤ 28 → k < n →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, ¬ (n + i).Prime) →
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k

def H2 : Prop :=
  ∀ n k : ℕ, 29 ≤ k → k < n → n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    k^2 ≤ (Nat.log 2 n)^5 →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1.H1 := by
  intro small tail n k hk hkn hle hd hlog hcomp
  by_cases h : k ≤ 28
  · exact small n k hk h hkn hd (fun i => (hcomp i).2)
  exact tail n k (by omega) hkn hle hd hlog hcomp

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R3
