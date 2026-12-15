import OMAReductions.R_oeis_a002620_R1_H2_R2
import Mathlib

/-!
Each missed right half-interval with 2h ≤ m < 4h costs at least h^7
in a one-sided sixth moment of the length-h von Mangoldt deficit.
The charged starts for different m are disjoint. Only dyadic h are needed.
-/
namespace OMA.R_oeis_a002620_R1_H2_R2_H1_R1
open Finset ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 1023 →
    ∃ p : ℕ, p.Prime ∧ m*m+m < p ∧ p < (m+1)*(m+1)

def H2 : Prop := ∀ (w : ℕ → ℝ), (∀ i, 0 ≤ w i) → ∀ h : ℕ, 0 < h →
    ∀ A ⊆ Ico (2*h) (4*h), (∀ m ∈ A, (∑ i ∈ Ioo (m*m+m) ((m+1)*(m+1)), w i) = 0) →
    (A.card:ℝ) * (h:ℝ)^7 ≤
      ∑ x ∈ Ico (4*h^2) (16*h^2), (max 0 ((h:ℝ) - ∑ i ∈ Ioc x (x+h), w i))^6

/-- Remaining dyadic mean-value estimate. -/
def H3 : Prop := ∀ k : ℕ, 9 ≤ k →
    let h : ℕ := 2^k
    (∑ x ∈ Ico (4*h^2) (16*h^2),
      (max 0 ((h:ℝ) - ∑ i ∈ Ioc x (x+h), ArithmeticFunction.vonMangoldt i))^6) < (h:ℝ)^7

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002620_R1_H2_R2.H1 := by
  intro small charge bound m pos
  by_cases cut : m ≤ 1023
  · obtain ⟨p,hp,l,r⟩ := small m pos cut
    exact (sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)).mpr
      ⟨p,mem_Ioo.mpr ⟨l,r⟩,vonMangoldt_pos_iff.mpr hp.isPrimePow⟩
  let k := Nat.log 2 (m/2)
  let h := 2^k
  have large : 9 ≤ k := by
    have H := Nat.log_mono_right (b := 2) (show 2^9 ≤ m/2 by omega)
    rw [Nat.log_pow (by decide)] at H
    exact H
  have lo : h ≤ m/2 := Nat.pow_log_le_self _ (by omega)
  have hi : m/2 < 2*h := by
    have H := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m/2)
    rw [pow_succ'] at H
    exact H
  by_contra! empty
  have eq := le_antisymm empty (sum_nonneg (fun _ _ => vonMangoldt_nonneg))
  have C := charge vonMangoldt (fun _ => vonMangoldt_nonneg) h (by unfold h;positivity)
    {m} (singleton_subset_iff.mpr (mem_Ico.mpr ⟨by omega,by omega⟩)) (by simpa using eq)
  simp only [card_singleton,Nat.cast_one,one_mul] at C
  exact (not_lt_of_ge C) (bound k large)

end OMA.R_oeis_a002620_R1_H2_R2_H1_R1
