import OMAReductions.R_Erdos979_erdos_979_R2
import Mathlib

/-!
A nonconcentration criterion for the prime power sum problem.
At any length t between 1 and k, it suffices to find a nonempty
equal-sum family in which no single prime occurs in a substantial
fraction of the representations. Neither a target sum nor a height
cutoff is prescribed. Length t may vary with the concentration bound.

H2 extracts disjoint supports avoiding all small primes by a finite
covering argument. H3 pads identically to reach the original length.
The converse follows by erasing one occurrence of a common prime and
inducting down in length; see the companion result on concentration.
-/

namespace OMA.R_Erdos979_erdos_979_R2_H2_R2
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k ≥ 2, ∀ B : ℕ, ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ ∃ n : ℕ, ∃ S : Finset (Multiset ℕ),
    (∀ P ∈ S, P.card = t ∧ (∀ p ∈ P, Nat.Prime p) ∧ n = (P.map (· ^ k)).sum) ∧
    ∀ p : ℕ, B * (S.filter (fun P => p ∈ P)).card < S.card

def H2 : Prop :=
  ∀ (k M N : ℕ) (S : Finset (Multiset ℕ)),
    (∀ P ∈ S, 1 ≤ P.card ∧ P.card ≤ k) →
    (∀ p : ℕ, (N + M*k) * (S.filter (fun P => p ∈ P)).card < S.card) →
    ∃ T ⊆ S, T.card = M ∧ (∀ P ∈ T, ∀ p ∈ P, N ≤ p) ∧
      ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ∀ p ∈ P, p ∉ Q

def H3 : Prop :=
  ∀ (k t n M N : ℕ), 2 ≤ k → 1 ≤ t → t ≤ k →
    ∀ S : Finset (Multiset ℕ), S.card = M →
    (∀ P ∈ S, P.card = t ∧ (∀ p ∈ P, Nat.Prime p) ∧ n = (P.map (· ^ k)).sum) →
    (∀ P ∈ S, ∀ p ∈ P, N ≤ p) →
    ∃ m : ℕ, N ≤ m ∧ ∃ T : Finset (Multiset ℕ), T.card = M ∧
      ∀ P ∈ T, P ∈ Erdos979.solutionSet m k

theorem main : H1 → H2 → H3 → OMA.R_Erdos979_erdos_979_R2.H2 := by
  intro sparse pack pad k hk M N
  obtain ⟨t,ht,htk,n,S,hs,hb⟩ := sparse k hk (N+M*k)
  obtain ⟨T,sub,card,large,_⟩ := pack k M N S
    (fun P hP => by rw [(hs P hP).1]; exact ⟨ht,htk⟩) hb
  exact pad k t n M N hk ht htk T card (fun P hP => hs P (sub hP)) large

end OMA.R_Erdos979_erdos_979_R2_H2_R2
