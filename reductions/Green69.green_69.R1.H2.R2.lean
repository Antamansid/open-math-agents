import OMAReductions.R_Green69_green_69_R1
import Mathlib

/-!
Extract a large induced configuration with uniform cut expansion in the
graph of pairs having a third point. Maximizing a penalized pair count per vertex
gives a surplus on every cut. One must charge lost internal pairs too:
a pair may cease to be rich after its sole witnesses on the other side
are removed. For each fixed first endpoint these lost partners inject
into the rich partners across the cut. This costs a factor of two.
-/
namespace OMA.R_Green69_green_69_R1_H2_R2
open Green69 Finset
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ A : Finset (ℝ × ℝ),
    δ * (A.card : ℝ)^2 ≤ numPairsWithThird A →
    ∃ U ⊆ A, (δ/2) * A.card ≤ U.card ∧
    ∀ B ⊆ U,
      (δ/4) * (B.card : ℝ) * ((U \ B).card : ℝ) ≤
        (((B ×ˢ (U \ B)).filter (fun p => p.1 ≠ p.2 ∧
          ∃ z ∈ U, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∀ U : Finset (ℝ × ℝ), AtMostOnLine k U →
    (∀ B ⊆ U,
      η * (B.card : ℝ) * ((U \ B).card : ℝ) ≤
        (((B ×ˢ (U \ B)).filter (fun p => p.1 ≠ p.2 ∧
          ∃ z ∈ U, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])).card : ℝ)) →
    ∃ S ⊆ U, c * U.card ≤ S.card ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1.H2 := by
  intro extract cubic k hk δ hd
  obtain ⟨c,hc,h⟩ := cubic k hk (δ/4) (by positivity)
  refine ⟨c * (δ/2),by positivity,?_⟩
  intro A hA ha
  obtain ⟨U,hu,hsize,hcut⟩ := extract δ hd A ha
  obtain ⟨S,hs,hl,hS⟩ := h U (fun X hX => hA X (hX.trans hu)) hcut
  exact ⟨S,hs.trans hu,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hsize hc.le).trans hl,hS⟩

end OMA.R_Green69_green_69_R1_H2_R2
