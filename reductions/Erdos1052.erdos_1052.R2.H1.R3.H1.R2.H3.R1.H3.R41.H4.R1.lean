import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41
import Mathlib

/-! A quantitative cut for the repeated odd components of a unitary perfect number.

Let A be their full product, V the product of their successors.
Every factor of V is even. The rest of the successor product comes
from the power of two and the simple odd primes. The two gcds
below measure only the parts of those sources entering A.
Their product must grow at least as fast as three quarters of
two to the number of repeated odd components. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop := ∀ A V L U k : ℕ, 0 < A → 0 < V → Odd A → 2^k ∣ V →
    A ∣ V * L * U → 3*V ≤ 4*A → 3*2^k ≤ 4*(A.gcd L * A.gcd U)

def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∏ p ∈ R, p ^ n.factorization p) ∣
      (∏ p ∈ R, (1 + p ^ n.factorization p)) * (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ S, (1 + p))

def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → Nat.gcd (∏ p ∈ R, p ^ n.factorization p)
      (1 + 2 ^ n.factorization 2) ≤ B

def H4 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → Nat.gcd (∏ p ∈ R, p ^ n.factorization p)
      (∏ p ∈ S, (1 + p)) ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41.H4 := by
  rintro cut balance ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨4*(B*C),?_⟩
  intro n hn _ _ S R hs ha _ small _ _ _ _
  let f := fun p : ℕ => p ^ n.factorization p
  let A := ∏ p ∈ R, f p
  let V := ∏ p ∈ R, (1 + f p)
  have odd (p : ℕ) (hp : p ∈ R) : Odd (f p) := by
    obtain ⟨h,h₂,_⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors h).odd_of_ne_two h₂).pow
  have pos (p : ℕ) (hp : p ∈ R) : 0 < f p := by
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have hA : 0 < A := prod_pos pos
  have hV : 0 < V := prod_pos (fun p _ => Nat.add_pos_left (by decide) _)
  have ho : Odd A := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (odd p hp))
  have hd : 2^R.card ∣ V := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    exact even_iff_two_dvd.mp (odd p hp).one_add
  have eq : (∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = (V : ℚ)/A := by
    unfold V A
    rw [Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have h : (0 : ℚ) < f p := by exact_mod_cast pos p hp
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self h.ne',one_div,add_comm]
    simp only [f,Nat.cast_pow]
  rw [eq,div_le_div_iff₀ (by exact_mod_cast hA) (by decide)] at small
  have hle : 3*V ≤ 4*A := by
    rw [mul_comm] at small
    exact_mod_cast small
  have hc := cut A V _ _ R.card hA hV ho hd (balance n hn ha) hle
  have he := hc.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (hB n hn hs) (hC n hn hs)))
  have ht : R.card < 2 ^ R.card := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1
