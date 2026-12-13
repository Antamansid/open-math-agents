import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

/-!
For any nonempty block of repeated prime bases at least seven, write its
unitary abundancy B/A in lowest terms as (D+g)/D. Its denominator must
divide the *external* numerator Y, and its numerator the external 2X'
where X' is the complementary component product. The gap g is restricted
by a mod-30 product bound, independently of the size of the block.

H1 proves these cut constraints for every unitary perfect number. H2
retains the open cardinality bound only for bases at least seven,
with all cuts available. This uses the odd-prime balance which is
absent from the two-adic budget alone.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ (T : Finset ℕ) (ht : T.Nonempty), T ⊆ R → (∀ p ∈ T, 7 ≤ p) →
      let A := ∏ p ∈ T, p ^ n.factorization p
      let B := ∏ p ∈ T, (1 + p ^ n.factorization p)
      let X := 2 * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
      let Y := ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)
      ∃ D g : ℕ, D ∣ A ∧ D ∣ Y ∧ D + g ∣ X ∧ 2 ^ T.card ∣ D + g ∧
        0 < g ∧ (112 * T.min' ht - 602) * g < 30 * D ∧
        B * D = A * (D + g) ∧ Nat.Coprime D g

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    (∀ (T : Finset ℕ) (ht : T.Nonempty), T ⊆ R → (∀ p ∈ T, 7 ≤ p) →
      let A := ∏ p ∈ T, p ^ n.factorization p
      let B := ∏ p ∈ T, (1 + p ^ n.factorization p)
      let X := 2 * ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
      let Y := ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)
      ∃ D g : ℕ, D ∣ A ∧ D ∣ Y ∧ D + g ∣ X ∧ 2 ^ T.card ∣ D + g ∧
        0 < g ∧ (112 * T.min' ht - 602) * g < 30 * D ∧
        B * D = A * (D + g) ∧ Nat.Coprime D g) →
    (R.filter (fun p => 7 ≤ p)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H3 := by
  rintro hcut ⟨K, hK⟩
  refine ⟨K + 2, ?_⟩
  intro n hn S R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hh := hK n hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ (hcut n hn)
  have sub : R ⊆ R.filter (fun p => 7 ≤ p) ∪ {3,5} := by
    intro p hp
    by_cases h : 7 ≤ p
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,h⟩))
    obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hp
    have hu := Nat.prime_of_mem_primeFactors hm
    have ho := Nat.odd_iff.mp (hu.odd_of_ne_two hne)
    have hl := hu.two_le
    exact Finset.mem_union.mpr (Or.inr (by simp; omega))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hh (by decide)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R3
