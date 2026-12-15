import FormalConjectures.OEIS.«219023»
import Mathlib

/-!
For the displacement d from n the three forms are n+d and n²±d.
The local forbidden classes are -n, -n² and n² modulo a prime. Their
number is one at 2 or divisors of n, and two at odd divisors of n²-1.
The local model exceeds three throughout the range. H4 is an open
one-sided sieve estimate, allowing both a factor loss and an additive error.
-/
namespace OMA.R_OeisA219023_conjecture_2_R3
open Finset

def H1 : Prop := ∀ n d : ℕ, 3512 < n → d ∈ ((Ico 1 n).filter (fun d => ∀ p ∈ (range (n+1)).filter Nat.Prime,
        ¬ p ∣ n+d ∧ ¬ p ∣ n^2+d ∧ ¬ p ∣ n^2-d)) →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n+p).Prime ∧ (n^2+n-p).Prime

def H2 : Prop := ∀ n : ℕ, 3512 < n →
    (∏ p ∈ range (n+1), (if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1)) ≤ 6 * (∏ p ∈ (range (n+1)).filter Nat.Prime,
        (1 - (if p=2 ∨ p ∣ n then (1:ℝ) else if p ∣ n^2-1 then 2 else 3)/p))

def H3 : Prop := ∀ n : ℕ, 3512 < n →
    18 < ((n:ℝ)-1)*(∏ p ∈ range (n+1), (if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1))

def H4 : Prop := ∀ n : ℕ, 3512 < n →
    ((n:ℝ)-1)*(∏ p ∈ (range (n+1)).filter Nat.Prime,
        (1 - (if p=2 ∨ p ∣ n then (1:ℝ) else if p ∣ n^2-1 then 2 else 3)/p)) ≤
    3 + 6*(((Ico 1 n).filter (fun d => ∀ p ∈ (range (n+1)).filter Nat.Prime,
        ¬ p ∣ n+d ∧ ¬ p ∣ n^2+d ∧ ¬ p ∣ n^2-d)).card:ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA219023.conjecture_2 := by
  intro extract localBound lower estimate n hn
  let S := ((Ico 1 n).filter (fun d => ∀ p ∈ (range (n+1)).filter Nat.Prime,
        ¬ p ∣ n+d ∧ ¬ p ∣ n^2+d ∧ ¬ p ∣ n^2-d))
  let V := (∏ p ∈ (range (n+1)).filter Nat.Prime,
        (1 - (if p=2 ∨ p ∣ n then (1:ℝ) else if p ∣ n^2-1 then 2 else 3)/p))
  let W := (∏ p ∈ range (n+1), (if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1))
  have a : W ≤ 6*V := localBound n hn
  have b : 18 < ((n:ℝ)-1)*W := lower n hn
  have c : ((n:ℝ)-1)*V ≤ 3+6*(S.card:ℝ) := estimate n hn
  have pos : 0 ≤ (n:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have card : 0 < (S.card:ℝ) := by linarith [mul_le_mul_of_nonneg_left a pos]
  obtain ⟨d,h⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast card)
  exact extract n d hn h

end OMA.R_OeisA219023_conjecture_2_R3
