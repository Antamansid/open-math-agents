import OMAReductions.R_oeis_a235709_R1
import Mathlib

/-! A235709 via additive pairs. For p ≡ 5,7 mod 8 the two
Mersenne residues at distinct prime exponents of sum p-1 have
opposite quadratic characters. An equal pair forces 3 square.
For p ≡ 1,3 mod 8, prime exponents one step from a multiple
of the order of 2 work instead. Reduce to a weakened Goldbach
condition in two classes and a residual problem in two others. -/
namespace OMA.R_oeis_a235709_R1_H2_R2

open OMA.S_oeis_a235709

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p →
    ((p%24=5 ∨ p%24=7) → p ≤ 8000001 ∨
      ((∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=p-1) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q<p ∧ r<p ∧ (2 : ZMod p)^(q+r)=1)) →
    ((p%24=17 ∨ p%24=19) →
      (∃ q : ℕ, q.Prime ∧ q<p ∧ ((2 : ZMod p)^(q-1)=1 ∨ (2 : ZMod p)^(q+1)=1))) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsQuadraticResidue (2^q-1) p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8000001 < p → (p%24=5 ∨ p%24=7) →
    ((∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=p-1) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q<p ∧ r<p ∧ (2 : ZMod p)^(q+r)=1)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 700 < p → (p%24=17 ∨ p%24=19) →
    ¬ (∃ q : ℕ, q.Prime ∧ q<p ∧ ((2 : ZMod p)^(q-1)=1 ∨ (2 : ZMod p)^(q+1)=1)) →
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsQuadraticResidue (2^q-1) p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a235709_R1.H2 := by
  intro transfer pairs residual p large hp big
  by_cases near : (p%24=17 ∨ p%24=19) →
      (∃ q : ℕ, q.Prime ∧ q<p ∧ ((2 : ZMod p)^(q-1)=1 ∨ (2 : ZMod p)^(q+1)=1))
  · refine transfer p hp big (fun rem => ?_) near
    exact or_iff_not_imp_left.mpr fun h => pairs p hp (lt_of_not_ge h) rem
  obtain ⟨cl,h⟩ := Classical.not_imp.mp near
  exact residual p hp large cl h

end OMA.R_oeis_a235709_R1_H2_R2

