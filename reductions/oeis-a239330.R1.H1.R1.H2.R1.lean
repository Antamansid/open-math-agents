import OMAReductions.R_oeis_a239330_R1_H1_R1

/-!
The finite check supplies two witnesses even when the first block is prime.
For the branch here, the first block cannot be one of them. The lookup proof
uses a sieve with one marked bit per prime and 18 bits between consecutive slots.
-/
namespace OMA.R_oeis_a239330_R1_H1_R1_H2_R1

/-- Two distinct odd-prime parameters, uniformly for the even numbers through 512. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 512 → Even n →
    ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ 2*k+1 ≤ n ∧ (2*j+1).Prime ∧ (2*k+1).Prime ∧
      (Nat.primeCounting (n*(j+1)) - Nat.primeCounting (n*j)).Prime ∧
      (Nat.primeCounting (n*(k+1)) - Nat.primeCounting (n*k)).Prime

/-- Remaining even inputs whose first block fails. -/
def H2 : Prop := ∀ n : ℕ, 512 < n → Even n →
    ¬ (Nat.primeCounting (n*2)-Nat.primeCounting n).Prime →
    ∃ j k : ℕ, 2 ≤ j ∧ j < k ∧ 2*k+1 ≤ n ∧ (2*j+1).Prime ∧ (2*k+1).Prime ∧
      (Nat.primeCounting (n*(j+1)) - Nat.primeCounting (n*j)).Prime ∧
      (Nat.primeCounting (n*(k+1)) - Nat.primeCounting (n*k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239330_R1_H1_R1.H2 := by
  intro small large n hn he bad
  have fail : ¬ (Nat.primeCounting (n*2)-Nat.primeCounting n).Prime := by
    change ¬ (Nat.primeCounting (n*(1+1))-Nat.primeCounting (n*1)).Prime at bad
    simpa using bad
  have hits : ∃ j k : ℕ, 2 ≤ j ∧ j < k ∧ 2*k+1 ≤ n ∧ (2*j+1).Prime ∧ (2*k+1).Prime ∧
      (Nat.primeCounting (n*(j+1)) - Nat.primeCounting (n*j)).Prime ∧
      (Nat.primeCounting (n*(k+1)) - Nat.primeCounting (n*k)).Prime := by
    rcases le_or_gt n 512 with h|h
    · obtain ⟨j,k,hj,lt,hi,p,q,a,b⟩ := small n hn h he
      have ne : j ≠ 1 := by rintro rfl; exact fail (by simpa using a)
      exact ⟨j,k,by omega,lt,hi,p,q,a,b⟩
    exact large n h he fail
  obtain ⟨j,k,hj,lt,hi,p,q,a,b⟩ := hits
  exact ⟨j,k,hj,lt,⟨by omega,by omega,p,a⟩,⟨by omega,hi,q,b⟩⟩
end OMA.R_oeis_a239330_R1_H1_R1_H2_R1
