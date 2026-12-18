import FormalConjectures.OEIS.«167604»
import Mathlib

/-! A growth criterion for Chua's greedy sequence.

The cut of Yi Yu (Zenodo 24769245) suggests looking at many missing primes
simultaneously. Sieve for p = 1 mod 4 with p-1 free of small odd factors.
Large subgroup indices can be discarded by the larger sieve. For the other
moduli take one common half of the list and amplify using k-fold products.
H3 asks only for the resulting residue restrictions, without large character
sum assumptions. H4 asks for a very weak lower bound along a subsequence.
The finite estimates H1 and H2 do not use any asymptotic prime gap input. -/

namespace OMA.R_OeisA167604_conjecture_R2
open Finset

def H1 : Prop :=
  ∀ (A P : Finset ℕ) (k U : ℕ),
    (∀ r ∈ A, Odd r) →
    (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ p ≤ U ∧
      (A.filter (fun (r : ℕ) => jacobiSym (r : ℤ) p ≠ 1)).card ≤ 4 * U) →
    16 * k * U ≤ A.card →
    (↑(P.card.choose k) : ℤ) * (A.card : ℤ)^2 ≤
      4 * ∑ m ∈ range (U^k+1), (∑ r ∈ A, jacobiSym m r)^2

def H2 : Prop :=
  ∀ (A : Finset ℕ) (X Y : ℕ), 1 ≤ X → X^3 ≤ Y →
    (∀ r ∈ A, r.Prime ∧ Odd r ∧ r ≤ X) →
    (∑ m ∈ range (Y+1), (∑ r ∈ A, jacobiSym m r)^2) ≤ 3 * (Y:ℤ) * A.card

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ n ≥ 1, OeisA167604.a n ≠ p) →
    ∀ k : ℕ, 1 ≤ k → ∃ T : ℕ, ∀ B : Finset ℕ, T ≤ B.card →
    (∀ r ∈ B, r.Prime ∧ Odd r ∧ r ≤ B.card^k ∧ ∃ n ≥ 1, OeisA167604.a n = r) →
    ∃ (A P : Finset ℕ) (U : ℕ), A ⊆ B ∧ B.card ≤ U^5 ∧
      1 ≤ U ∧ 16 * k * U ≤ A.card ∧ U^k ≤ U * P.card.choose k ∧
      ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ p ≤ U ∧
        (A.filter (fun (r : ℕ) => jacobiSym (r : ℤ) p ≠ 1)).card ≤ 4 * U

def H4 : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ T : ℕ, ∃ B : Finset ℕ, T ≤ B.card ∧
    ∀ r ∈ B, r.Prime ∧ Odd r ∧ r ≤ B.card^d ∧ ∃ n ≥ 1, OeisA167604.a n = r

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA167604.conjecture := by
  rintro lower upper extract ⟨d,hd,grow⟩ p hp
  by_contra! hmiss
  let k := 15*d
  have hk : 1 ≤ k := by unfold k; omega
  obtain ⟨T,ht⟩ := extract p hp hmiss k hk
  obtain ⟨B,hB,hb⟩ := grow (T+1)
  obtain ⟨A,P,U,sub,sz,hu,ha,hm,hp'⟩ := ht B (by omega)
    (fun r hr => ⟨(hb r hr).1,(hb r hr).2.1,
      (hb r hr).2.2.1.trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega)),(hb r hr).2.2.2⟩)
  have ex : (B.card ^ d)^3 ≤ U^k := by
    refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left sz d) 3) ?_
    rw [← pow_mul, ← pow_mul, show 5*(d*3) = k by unfold k; omega]
  have lt := lower A P k U (fun r hr => (hb r (sub hr)).2.1) hp' ha
  have ut := upper A (B.card^d) (U^k) (Nat.one_le_pow _ _ (by omega)) ex
    (fun r hr => ⟨(hb r (sub hr)).1,(hb r (sub hr)).2.1,(hb r (sub hr)).2.2.1⟩)
  have hbig : 16 * U ≤ A.card := by
    calc 16 * U = 16 * 1 * U := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hk)) ha
  have ap : 0 < A.card := by omega
  have m : (U:ℤ)^k ≤ (U:ℤ) * P.card.choose k := by exact_mod_cast hm
  have a : 16 * (U:ℤ) ≤ A.card := by exact_mod_cast hbig
  have v : (16:ℤ) * U ^ k * A.card ≤ (P.card.choose k : ℤ) * (A.card:ℤ)^2 := by
    calc
      _ ≤ 16 * ((U:ℤ) * P.card.choose k) * A.card := by gcongr
      _ = (16 * (U:ℤ)) * (P.card.choose k) * A.card := by ring
      _ ≤ (A.card:ℤ) * P.card.choose k * A.card := by gcongr
      _ = _ := by ring
  push_cast at ut
  have pos : 0 < (U:ℤ)^k * A.card := by positivity
  linarith only [v, lt, ut, pos]

end OMA.R_OeisA167604_conjecture_R2
