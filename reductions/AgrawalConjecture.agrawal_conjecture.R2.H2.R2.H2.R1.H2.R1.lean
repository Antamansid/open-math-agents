import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1

/-!
For the inert classes modulo 8, turn the intersection of two exceptional
sets into fourth-power divisibility for one integer sequence. The real
part in that sequence has initial terms 1, 2 and recurrence
T(n+2) = 4 T(n+1) - 2 T(n). Check the finite range separately.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1

/-- Compress the two exceptional congruences into a single norm condition. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p%8=3 ∨ p%8=5) →
    ((p:ℤ)^4 ∣ (2:ℤ)^(p-1)+1-((2+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).re ↔
      2^(p-1) ≡ 1 [MOD p^2] ∧ (p:ℤ)^2 ∣ ((1+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).im)

/-- Finite base-two sieve, including composite indices of the indicated classes. -/
def H2 : Prop :=
  ∀ p : ℕ, p < 262144 → (p%8=3 ∨ p%8=5) → 2^(p-1) ≡ 1 [MOD p^2] → p=1093

/-- Single trace sequence obstruction. No Wieferich input is assumed. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 262144 ≤ p → (p%8=3 ∨ p%8=5) →
    ¬ (p:ℤ)^4 ∣ (2:ℤ)^(p-1)+1-((2+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).re

set_option maxRecDepth 8192 in
lemma pell_1093 : ¬ (1093:ℤ)^2 ∣ ((1+Zsqrtd.sqrtd : Zsqrtd 2)^1094).im := by decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 p hp h8 hw hi
  by_cases h : p < 262144
  · have := h2 p h h8 hw
    subst p
    exact pell_1093 hi
  exact h3 p hp (le_of_not_gt h) h8 ((h1 p hp h8).mpr ⟨hw,hi⟩)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1
