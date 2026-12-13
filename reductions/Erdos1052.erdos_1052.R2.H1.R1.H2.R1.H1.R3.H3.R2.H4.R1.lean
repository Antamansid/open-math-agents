import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2
import Mathlib

/-!
Two independent reasons why a uniform pure-sink product bound could fail:
one odd part could escape to infinity, or one fixed odd part could occur
with unbounded multiplicity. For the latter we can count all simple
primes, independent of the repeated core. Indeed two copies of the same
odd part force its square to divide n, so that odd part lies in the core.

H3 proves that even simultaneous contributions cannot be clipped by
the gcd and proves the repeated-value property. H4 handles the finite
product bound. H1 and H2 are the residual arithmetic questions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1
open Finset

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      ∀ p ∈ S, ordCompl[2] (p + 1) ∣ c → ordCompl[2] (p + 1) ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 1 < k → ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (S.filter (fun p => ordCompl[2] (p + 1) = k)).card ≤ M

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = (∏ p ∈ T, ordCompl[2] (p + 1)) ∧
    ∀ k : ℕ, 1 < k → 2 ≤ (S.filter (fun p => ordCompl[2] (p + 1) = k)).card → k ∣ c

def H4 : Prop :=
  ∀ (B : ℕ) (M : ℕ → ℕ), ∃ A : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ),
    (∀ p ∈ S, f p ∣ c → f p ≤ B) →
    (∀ k : ℕ, 1 < k → (S.filter (fun p => f p = k)).card ≤ M k) →
    (∏ p ∈ S.filter (fun p => 1 < f p ∧ f p ∣ c), f p) ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2.H4 := by
  classical
  rintro ⟨B,hB⟩ hM hexact hfin _ _ _ _ _
  choose! M hm using hM
  obtain ⟨A,hA⟩ := hfin B M
  refine ⟨A, ?_⟩
  intro n hn S R c hs hr ha
  exact (hexact n hn).1.le.trans (hA S (fun p => ordCompl[2] (p+1)) c
    (hB n hn hs hr ha) (fun k hk => hm k hk n hn hs hr ha))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1
