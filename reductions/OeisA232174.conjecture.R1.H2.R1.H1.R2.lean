import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1
import Mathlib

/-! Two first-moment estimates after sieving to n^(4/5).

A divisor in the final window is counted once per incidence, not just
once per candidate. For the linear form it suffices to count divisors
up to its square root. The two estimates do not require any information
on how the final obstructions correlate. -/

namespace OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R2

open Finset

private theorem survivor_count (S P G : Finset ℕ) (B C : ℕ → Finset ℕ)
    (cover : ∀ y ∈ S, y ∉ G → (∃ p ∈ P, y ∈ B p) ∨ (∃ p ∈ P, y ∈ C p)) :
    S.card ≤ G.card + (∑ p ∈ P, (B p).card) + ∑ p ∈ P, (C p).card := by
  have sub : S ⊆ G ∪ P.biUnion B ∪ P.biUnion C := by
    intro y hy
    simp only [mem_union, mem_biUnion]
    by_cases h : y ∈ G
    · exact Or.inl (Or.inl h)
    rcases cover y hy h with hB | hC
    · exact Or.inl (Or.inr hB)
    · exact Or.inr hC
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) card_biUnion_le))

/-- The linear divisor incidence sum is strictly below half the initial count. -/
def H1 : Prop :=
  ∀ n : ℕ, 6000 < n →
    let L := fun y : ℕ => n - y + n * y
    let Q := fun y : ℕ => (n - y)^2 + n * y^2
    let S := (Ico 1 n).filter (fun y => n^4 < (L y).minFac^5 ∧ n^4 < (Q y).minFac^5)
    let P := (Icc 2 n).filter (fun p => p.Prime ∧ n^4 < p^5)
    2 * (∑ p ∈ P, (S.filter fun y => p^2 ≤ L y ∧ p ∣ L y).card) < S.card

/-- The quadratic divisor incidence sum is at most half the initial count. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n →
    let L := fun y : ℕ => n - y + n * y
    let Q := fun y : ℕ => (n - y)^2 + n * y^2
    let S := (Ico 1 n).filter (fun y => n^4 < (L y).minFac^5 ∧ n^4 < (Q y).minFac^5)
    let P := (Icc 2 n).filter (fun p => p.Prime ∧ n^4 < p^5)
    2 * (∑ p ∈ P, (S.filter fun y => p ∣ Q y).card) ≤ S.card

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1_H2_R1.H1 := by
  intro hl hq n hn
  let L := fun y : ℕ => n - y + n * y
  let Q := fun y : ℕ => (n - y)^2 + n * y^2
  let S := (Ico 1 n).filter (fun y => n^4 < (L y).minFac^5 ∧ n^4 < (Q y).minFac^5)
  let P := (Icc 2 n).filter (fun p => p.Prime ∧ n^4 < p^5)
  let B := fun p : ℕ => S.filter fun y => p^2 ≤ L y ∧ p ∣ L y
  let C := fun p : ℕ => S.filter fun y => p ∣ Q y
  let G := (Ico 1 n).filter fun y => (L y).Prime ∧ n < (Q y).minFac
  have hb : 2 * (∑ p ∈ P, (B p).card) < S.card := hl n hn
  have hc : 2 * (∑ p ∈ P, (C p).card) ≤ S.card := hq n hn
  have window (a : ℕ) (ha : 1 < a) (hs : n^4 < a.minFac^5) (hu : a.minFac ≤ n) :
      a.minFac ∈ P := by
    have hp := Nat.minFac_prime ha.ne'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hu⟩, hp, hs⟩
  have count := survivor_count S P G B C (by
    intro y hy hbad
    obtain ⟨hI, hl0, hq0⟩ := mem_filter.mp hy
    obtain ⟨hy1, hyn⟩ := mem_Ico.mp hI
    have hL : 1 < L y := by
      dsimp [L]
      nlinarith [Nat.mul_le_mul_left n hy1]
    by_cases hp : (L y).Prime
    · have hQ : 1 < Q y := by
        dsimp [Q]
        have hy2 : 1 ≤ y^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left n hy2]
      have hsmall : (Q y).minFac ≤ n := le_of_not_gt fun h =>
        hbad (mem_filter.mpr ⟨hI, hp, h⟩)
      exact Or.inr ⟨_, window _ hQ hq0 hsmall, mem_filter.mpr ⟨hy, Nat.minFac_dvd _⟩⟩
    · have hs := Nat.minFac_sq_le_self (by omega : 0 < L y) hp
      have hbound : L y ≤ n^2 := by
        dsimp [L]
        have hprod := Nat.mul_le_mul_left n (show y + 1 ≤ n by omega)
        nlinarith [show n - y ≤ n from Nat.sub_le _ _]
      have hsmall : (L y).minFac ≤ n := by nlinarith
      exact Or.inl ⟨_, window _ hL hl0 hsmall, mem_filter.mpr ⟨hy, hs, Nat.minFac_dvd _⟩⟩)
  exact card_pos.mp (show 0 < G.card by omega)

end OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R2
