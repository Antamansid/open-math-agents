import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1
import Mathlib
/-!
A sparse necessary test for the indices in A376337.
Write k for the number of prime factors of the odd companion.
H1 links their product and totient, and forces a factor of 16 per prime.
H2 bounds the next prime in terms of the preceding product, giving
64 u^3 < 2^(4k). This leaves only the explicit modular test in H3
before the original predicate needs to be evaluated. Distinct indices
passing this test for a fixed base have cubic separation, proved separately.
-/
namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2
open OMA.S_oeis_a376337
open Finset

def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → IsTerm (p^(8*u)) →
    ∃ S : Finset ℕ, (∀ q ∈ S, 2 ≤ q) ∧
      2*(∏ q ∈ S, q) = p^(8*u)+1 ∧
      2*p*(∏ q ∈ S, (q-1)) = 2*(p-1)*(∏ q ∈ S,q)+p+1 ∧
      2^(4*S.card+1) ∣ (p-1)*p^(8*u-1)+2

def H2 : Prop :=
  ∀ p u : ℕ, 11 ≤ p → ∀ S : Finset ℕ, (∀ q ∈ S, 2 ≤ q) →
    2*(∏ q ∈ S, q) = p^(8*u)+1 →
    2*p*(∏ q ∈ S, (q-1)) = 2*(p-1)*(∏ q ∈ S,q)+p+1 →
    64*u^3 < 2^(4*S.card)

def H3 : Prop :=
  ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u →
    2^(Nat.log 2 (2*u^3)+7) ∣ (p-1)*p^(8*u-1)+2 →
    ¬ IsTerm (p^(8*u))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1.H2 := by
  intro data precision tail p u hp hp8 hp11 hu ht
  obtain ⟨S,hS,hm,he,hd⟩ := data p u hp hp8 hp11 hu ht
  have hh := precision p u hp11 S hS hm he
  have h := Nat.pow_log_le_self 2 (show 2*u^3 ≠ 0 by positivity)
  have cut : 2^(Nat.log 2 (2*u^3)+5) < 2^(4*S.card) := by
    rw [pow_add]
    norm_num
    omega
  have hv := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cut
  exact tail p u hp hp8 hp11 hu ((Nat.pow_dvd_pow _ (by omega :
    Nat.log 2 (2*u^3)+7 ≤ 4*S.card+1)).trans hd) ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2
