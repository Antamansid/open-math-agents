import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

/-!
Derive the integer core with exponent one from the qualitative
reciprocal-sum theorem. The transfer uses disjoint blocks of extremal
sets and gives the stronger little-o bound with a single logarithm.
-/
namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2

/-- The qualitative reciprocal progression theorem, in contrapositive
form. This is the external input still needed in this branch. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    Summable fun a : A => 1 / (a : ℝ)

/-- The transfer is local in the length k and has no quantitative
hypothesis about the sum of reciprocals. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∀ A : Set ℕ, A.IsAPOfLengthFree k → Summable fun a : A => 1 / (a : ℝ)) →
    ∀ b : ℕ, 0 < b → ∃ N₀ : ℕ, ∀ N ≥ N₀, b * Erdos3.r k N * Nat.log 2 N ≤ N

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2 := by
  intro qualitative transfer k hk
  obtain ⟨N₀,hN⟩ := transfer k hk (qualitative k hk) 1 (by decide)
  refine ⟨1,1,N₀,by decide,?_⟩
  intro N hn
  have hh := hN N hn
  rw [one_mul] at hh
  rw [pow_one,pow_one,pow_one,one_mul]
  exact (Nat.mul_le_mul_left _ (Nat.log_le_self 2 (Nat.log 2 N))).trans hh

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2
