import OMAReductions.R_OeisA219023_conjecture_2_R3

import Mathlib

/-! A lower envelope for the three-form sieve over the displacement from n. -/
namespace SquareShifts
open Finset
theorem extract : ∀ n d : ℕ, 3512 < n → d ∈ ((Ico 1 n).filter (fun d => ∀ p ∈ (range (n+1)).filter Nat.Prime,
        ¬ p ∣ n+d ∧ ¬ p ∣ n^2+d ∧ ¬ p ∣ n^2-d)) →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n+p).Prime ∧ (n^2+n-p).Prime := by
  intro n d hn mem
  obtain ⟨r,h⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ico.mp r
  have P (x : ℕ) (l : 2 ≤ x) (u : x < (n+1)^2)
      (test : ∀ p ∈ (range (n+1)).filter Nat.Prime, ¬p ∣ x) : x.Prime := by
    by_contra np
    have q := Nat.minFac_prime (by omega : x ≠ 1)
    have m := Nat.minFac_sq_le_self (by omega) np
    have t : x.minFac < n+1 := by nlinarith
    exact test _ (mem_filter.mpr ⟨mem_range.mpr t,q⟩) (Nat.minFac_dvd x)
  have size : 2*n ≤ n^2 := by nlinarith
  refine ⟨n+d,P _ (by omega) (by nlinarith) (fun p hp => (h p hp).1),by omega,by omega,?_,?_⟩
  · rw [show n^2-n+(n+d) = n^2+d by omega]
    exact P _ (by omega) (by nlinarith) (fun p hp => (h p hp).2.1)
  rw [show n^2+n-(n+d) = n^2-d by omega]
  exact P _ (by omega) (by nlinarith [Nat.sub_le (n^2) d]) (fun p hp => (h p hp).2.2)

end SquareShifts

theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R3.H1 := SquareShifts.extract
