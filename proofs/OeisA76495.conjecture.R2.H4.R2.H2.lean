import OMAReductions.R_OeisA76495_conjecture_R2_H4_R2
import Mathlib

/-! The cutoff applies to the odd square root u after removing factors
two and the largest prime. Neither of the two exponents is an input. -/
namespace SigmaTable
open Finset ArithmeticFunction

def squareSigma (u : ℕ) := ∏ q ∈ u.primeFactors, ∑ i ∈ range (2*u.factorization q + 1), q^i

theorem squareSigma_eq (u : ℕ) (pos : 0<u) : sigma 1 (u^2) = squareSigma u := by
  rw [sigma_apply]
  simp only [pow_one]
  rw [Nat.sum_divisors (by positivity),Nat.primeFactors_pow _ (by decide),Nat.factorization_pow]
  simp [squareSigma]

def safe (s m : ℕ) : Prop :=
  let b := m - s%m
  let q := s/b
  let c := s%b
  2 ≤ q → 0 < c → ¬ c*(q+1)^2 ∣ s+5*q

instance (s m : ℕ) : Decidable (safe s m) := by unfold safe; infer_instance

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 15000 in
theorem test : ∀ u ∈ List.range 1024, 3 ≤ u → u%2=1 →
    16*(squareSigma u)^2+5 < 2^64 ∧
    ∀ a ∈ List.range 64, 2 ≤ a → safe ((2*2^a-1)*squareSigma u) (2^a*u^2) := by decide +kernel

theorem screened (u a : ℕ) (lo : 3 ≤ u) (hi : u < 1024) (odd : Odd u) (ha : 2 ≤ a)
    (bound : 2^a ≤ 16*(sigma 1 (u^2))^2+5) :
    safe ((2*2^a-1)*sigma 1 (u^2)) (2^a*u^2) := by
  rw [squareSigma_eq _ (by omega)] at bound ⊢
  obtain ⟨le,t⟩ := test u (List.mem_range.mpr hi) lo (Nat.odd_iff.mp odd)
  have lim : a < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt bound le)
  exact t a (List.mem_range.mpr lim) ha

end SigmaTable

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R2.H2 := by
  exact SigmaTable.screened

