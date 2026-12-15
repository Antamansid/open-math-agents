import FormalConjectures.OEIS.«67836»
import Mathlib
/-!
The sequence has pairwise coprime gaps. Charge the reciprocal square of each
gap to its least prime factor. Missing p costs at least 3/(4p²), even if p
is the least prime factor of a composite gap. The total reciprocal square
of charges to primes above B is at most 1/B by telescoping.

H3 asks only for arbitrarily close approaches to the prime reciprocal-square
sum from below. No index bound or individual prime hits are assumed there.
-/
namespace OMA.R_OeisA67836_conjecture_R3
open Finset OeisA67836

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 59 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 29 ∧ a n = p

def H2 : Prop :=
  ∀ B k p : ℕ, p.Prime → p ≤ B → (∀ i < k, a (i+1) ≠ p) →
    (∑ i ∈ range k, 1 / (a (i+1) : ℚ)^2) + 3 / (4 * (p:ℚ)^2) ≤
      (∑ q ∈ (range (B+1)).filter Nat.Prime, 1 / (q:ℚ)^2) + 1 / (B:ℚ)

def H3 : Prop :=
  ∀ L : ℕ, 60 ≤ L → ∃ B k : ℕ, L ≤ B ∧
    (∑ q ∈ (range (B+1)).filter Nat.Prime, 1 / (q:ℚ)^2) ≤
      (∑ i ∈ range k, 1 / (a (i+1) : ℚ)^2) + 1 / (B:ℚ)

theorem main : H1 → H2 → H3 → type_of% @OeisA67836.conjecture := by
  intro small loss approx p hp
  by_cases h : p ≤ 59
  · obtain ⟨n,lo,_,e⟩ := small p hp h
    exact ⟨n,lo,e⟩
  obtain ⟨B,k,hB,ha⟩ := approx (4*p^2) (by nlinarith)
  by_contra no
  have hh := loss B k p hp (by nlinarith) (fun i _ he => no ⟨i+1,by omega,he⟩)
  have pb : (4:ℚ)*p^2 ≤ B := by exact_mod_cast hB
  have pos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have pp : (0:ℚ) < B := lt_of_lt_of_le (by positivity) pb
  have ex : 2 / (B:ℚ) < 3 / (4*(p:ℚ)^2) := by
    rw [div_lt_div_iff₀ pp (by positivity)]
    nlinarith
  rw [show (2:ℚ)/B = 1/B + 1/B by ring] at ex
  linarith only [ha,hh,ex]

end OMA.R_OeisA67836_conjecture_R3
