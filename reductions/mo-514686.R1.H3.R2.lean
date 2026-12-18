import OMAReductions.R_mo_514686_R1
import Mathlib

/-! A modular degree sieve for the lower bound on the cosine integral.

For each possible factor degree up to half the total, H2 asks for one
full-degree reduction whose factor degrees exclude that subset sum.
Different degrees may use different primes. The bit numbered zero is
initialized for the empty subset. Each irreducible of degree e updates
the mask b to the union of b and its shift by e.

The intended input is the primitive part of the integral eliminant
rescaled from V to 2^n X. This approach is motivated by bobjones523's
calculation for n equal to nineteen in Desk note 929547. No assertion
that every irreducible admits such certificates is needed. -/

namespace OMA.R_mo_514686_R1_H3_R2
open Polynomial

lemma constant_unit {P A : ℤ[X]} (hp : P.IsPrimitive) (ha : A ∣ P)
    (hz : A.natDegree = 0) : IsUnit A := by
  have he := eq_C_of_natDegree_eq_zero hz
  have hh : C (A.coeff 0) ∣ P := he ▸ ha
  exact Polynomial.isUnit_iff.mpr ⟨_,isPrimitive_iff_isUnit_of_C_dvd.mp hp _ hh,he.symm⟩

lemma lower {P : ℤ[X]} (hp : P.IsPrimitive) (hs : 0 < P.natDegree)
    (h : ∀ A : ℤ[X], A ∣ P → 0 < A.natDegree → 2*A.natDegree ≤ P.natDegree → False)
    (x : ℝ) (hx : aeval x P = 0) (R : ℚ[X]) (hr : R ≠ 0) (hz : aeval x R = 0) :
    P.natDegree ≤ R.natDegree := by
  have hi : Irreducible P := by
    refine ⟨not_isUnit_of_natDegree_pos P hs, ?_⟩
    intro A B he
    have ha : A ∣ P := ⟨B,he⟩
    have hb : B ∣ P := ⟨A,he.trans (mul_comm _ _)⟩
    have hn : A*B ≠ 0 := by
      rw [← he]
      exact ne_zero_of_natDegree_gt hs
    have hd := natDegree_mul (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2
    rw [← he] at hd
    by_cases hA : A.natDegree = 0
    · exact Or.inl (constant_unit hp ha hA)
    by_cases hB : B.natDegree = 0
    · exact Or.inr (constant_unit hp hb hB)
    rcases le_total A.natDegree B.natDegree with hle | hle
    · exact (h A ha (by omega) (by omega)).elim
    · exact (h B hb (by omega) (by omega)).elim
  have hi' : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (hp.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hx' : aeval x (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap,hx]
  have hl := natDegree_le_of_dvd (minpoly.dvd ℚ x hz) hr
  rw [← minpoly.eq_of_irreducible hi' hx', natDegree_mul hi'.ne_zero
    (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hi'.ne_zero))),
    natDegree_C,add_zero,natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at hl
  exact hl

def H1 : Prop :=
  ∀ (K : Type) [Field K] (f : ℤ →+* K) (P A : ℤ[X]) (fs : List K[X]),
    A ∣ P → (∀ F ∈ fs, Irreducible F) → P.map f = fs.prod →
    (P.map f).natDegree = P.natDegree →
    (fs.foldr (fun F b => b ||| (b <<< F.natDegree)) (1:ℕ)).testBit A.natDegree = true

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∃ P : ℤ[X], P.IsPrimitive ∧
    P.natDegree = Nat.choose (n-1) ((n-1)/2) ∧
    (∀ (u : ℝ), 1 < u → ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ∀ w : Fin n → ℂ,
      (∀ j, (w j)^2 - 2 * (u : ℂ) * w j + ζ ^ (j : ℕ) = 0) →
      (∀ j, 1 < ‖w j‖) → (∏ j, w j) = 2 ^ n → aeval (u^n) P = 0) ∧
    ∀ i : ℕ, 0 < i → 2*i ≤ P.natDegree →
      ∃ p : ℕ, p.Prime ∧ ∃ fs : List (ZMod p)[X],
        (∀ F ∈ fs, Irreducible F) ∧ P.map (Int.castRingHom (ZMod p)) = fs.prod ∧
        (P.map (Int.castRingHom (ZMod p))).natDegree = P.natDegree ∧
        (fs.foldr (fun F b => b ||| (b <<< F.natDegree)) (1:ℕ)).testBit i = false

theorem main : H1 → H2 → OMA.R_mo_514686_R1.H3 := by
  intro sieve input n ho hn u hu ζ hζ w hw ha hprod R hr hd hz
  obtain ⟨P,hP,hdeg,hroot,cover⟩ := input n ho hn
  have hs : 0 < P.natDegree := by rw [hdeg]; exact Nat.choose_pos (by omega)
  rw [← hdeg] at hd
  refine hd.not_ge (lower hP hs ?_ (u^n) (hroot u hu ζ hζ w hw ha hprod) R hr hz)
  intro A hA hpos hsmall
  obtain ⟨p,hp,fs,hf,he,hl,ht⟩ := cover A.natDegree hpos hsmall
  let : Fact p.Prime := ⟨hp⟩
  have hh := sieve (ZMod p) (Int.castRingHom (ZMod p)) P A fs hA hf he hl
  rw [ht] at hh
  contradiction

end OMA.R_mo_514686_R1_H3_R2
