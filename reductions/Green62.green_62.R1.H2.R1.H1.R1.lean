import OMAReductions.R_Green62_green_62_R1_H2_R1
import Mathlib

/-!
Separate the total rough fibre from its signed parity correlation.
On the cube-root rough set a composite has two prime factors counted
with multiplicity (R1), so the signs are the Liouville signs.
H2 and H3 are sufficient one-sided estimates, still open.
-/
namespace OMA.R_Green62_green_62_R1_H2_R1_H1_R1
open Finset Filter

/-- Swap the pair to count both orientations of a mixed product. -/
def H1 : Prop :=
  ∀ (R : Finset ℕ) (p x : ℕ),
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2
    let C := P.filter fun t => ¬ t.1.Prime ∧ t.2.Prime
    let s := fun i : ℕ => if i.Prime then (-1 : ℤ) else 1
    4 * (C.card : ℤ) + (∑ t ∈ P, s t.1 * s t.2) = P.card

/-- Unsigned upper sieve estimate for rough numbers. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let R := (range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2
    50 * ((p-1)*P.card) ≤ 51 * R.card^2

/-- A lower bound only, with an allowance of two percent of the unsigned mean. -/
def H3 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let R := (range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2
    let s := fun i : ℕ => if i.Prime then (-1 : ℤ) else 1
    (-((R.card : ℤ)^2)) ≤ 50 * ((p-1 : ℕ) : ℤ) * (∑ t ∈ P, s t.1 * s t.2)

theorem main : H1 → H2 → H3 → OMA.R_Green62_green_62_R1_H2_R1.H1 := by
  intro hi htot hsign
  filter_upwards [htot,hsign] with p ha hb
  intro hp x hx
  let R := (range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
  let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2
  let C := P.filter fun t => ¬ t.1.Prime ∧ t.2.Prime
  let s := fun i : ℕ => if i.Prime then (-1 : ℤ) else 1
  let T := ∑ t ∈ P, s t.1 * s t.2
  let semi := P.filter fun t => (t.1/t.1.minFac).Prime
  let S := semi.filter fun t => t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = true
  have he : 4 * (C.card : ℤ) + T = P.card := hi R p x
  have hu : 50 * ((p-1)*P.card) ≤ 51 * R.card^2 := ha hp x hx
  have hl : -((R.card : ℤ)^2) ≤ 50 * ((p-1 : ℕ) : ℤ) * T := hb hp x hx
  have hsc : S.card ≤ C.card := by
    apply card_le_card
    intro t ht
    obtain ⟨hsemi,_,_,hp'⟩ := mem_filter.mp ht
    obtain ⟨hm,hc⟩ := mem_filter.mp hsemi
    refine mem_filter.mpr ⟨hm,?_,of_decide_eq_true hp'⟩
    intro h
    rw [h.minFac_eq,Nat.div_self h.pos] at hc
    exact Nat.not_prime_one hc
  change 100*((p-1)*S.card) ≤ 26*R.card^2
  apply le_trans (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left (p-1) hsc))
  have hz : (100:ℤ)*(((p-1 : ℕ) : ℤ)*C.card) ≤ 26*(R.card : ℤ)^2 := by
    have hu' : (50:ℤ)*(((p-1 : ℕ) : ℤ)*P.card) ≤ 51*(R.card : ℤ)^2 := by exact_mod_cast hu
    linarith only [hu',hl, congrArg (fun z : ℤ => ((p-1 : ℕ) : ℤ)*z) he]
  exact_mod_cast hz

end OMA.R_Green62_green_62_R1_H2_R1_H1_R1
