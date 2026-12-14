import OMAReductions.R_oeis_a159082_R1
import Mathlib

/-!
A short-divisor parity criterion with a square-divisor error term.
The interval has length t³. We only pre-sieve squares of primes up to t.
H1 bounds larger square divisors by spacing solutions of negative Pell
equations at a fixed quotient. H2 counts the intermediate squares by
residue classes. H3 detects primes by parity for squarefree values.
The quantitative parity surplus H4 is left open.
-/
namespace OMA.R_oeis_a159082_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ c N D Q : ℕ, 0 < c → 0 < N → 4*N^2+c ≤ D^2*Q →
    ∀ S : Finset ℕ, (∀ k ∈ S, N ≤ k ∧ k < 2*N ∧
      ∃ d : ℕ, D ≤ d ∧ d^2 ∣ k^2+c) → S.card ≤ c*Q

def H2 : Prop :=
  ∀ c N t U : ℕ, 0 < c → 0 < t → 2*c ≤ t →
    ∀ S : Finset ℕ, (∀ k ∈ S, N ≤ k ∧ k < 2*N ∧
      ∃ p : ℕ, p.Prime ∧ t < p ∧ p < U ∧ p^2 ∣ k^2+c) →
    S.card*t ≤ 2*N+2*U*t

def H3 : Prop :=
  ∀ c k : ℕ, 0 < c → c ≤ k → Squarefree (k^2+c) →
    Odd ((Icc 1 k).filter (fun d => d ∣ k^2+c)).card → (k^2+c).Prime

def H4 : Prop :=
  ∀ c L : ℕ, 0 < c → ∃ t : ℕ, L < t ∧ ∃ S : Finset ℕ,
    (5*c+4)*t^2 < S.card ∧
    ∀ k ∈ S, t^3 ≤ k ∧ k < 2*t^3 ∧
      (∀ p : ℕ, p.Prime → p ≤ t → ¬ p^2 ∣ k^2+c) ∧
      Odd ((Icc 1 k).filter (fun d => d ∣ k^2+c)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a159082_R1.H1 := by
  classical
  intro large medium parity supply c hc _
  refine Set.infinite_of_forall_exists_gt ?_
  intro L
  obtain ⟨t,ht,S,hS,hmem⟩ := supply c (L+2*c) hc
  have ht0 : 0 < t := by omega
  have ht3 : t ≤ t^3 := by simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 3)
  let A := S.filter fun k => ∃ d : ℕ, t^2 ≤ d ∧ d^2 ∣ k^2+c
  let B := S.filter fun k => ∃ p : ℕ, p.Prime ∧ t < p ∧ p < t^2 ∧ p^2 ∣ k^2+c
  have hA : A.card ≤ c*(5*t^2) := by
    refine large c (t^3) (t^2) (5*t^2) hc (by positivity) ?_ A ?_
    · have h6 : t ≤ t^6 := by simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 6)
      linarith
    · intro k hk
      obtain ⟨hs,hd⟩ := mem_filter.mp hk
      exact ⟨(hmem k hs).1,(hmem k hs).2.1,hd⟩
  have hB : B.card ≤ 4*t^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    refine (medium c (t^3) t (t^2) hc ht0 (by omega) B ?_).trans (by ring_nf; exact le_rfl)
    intro k hk
    obtain ⟨hs,hd⟩ := mem_filter.mp hk
    exact ⟨(hmem k hs).1,(hmem k hs).2.1,hd⟩
  have hlt : (A ∪ B).card < S.card := by
    refine (card_union_le _ _).trans_lt ?_
    linarith
  obtain ⟨k,hk,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hlo,_,hsmall,hodd⟩ := hmem k hk
  refine ⟨k,⟨by omega,parity c k hc (by omega) ?_ hodd⟩,by omega⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  rw [← sq] at hd
  by_cases hpt : p ≤ t
  · exact hsmall p hp hpt hd
  apply hout
  by_cases h : t^2 ≤ p
  · exact mem_union_left _ (mem_filter.mpr ⟨hk,p,h,hd⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hk,p,hp,by omega,by omega,hd⟩)

end OMA.R_oeis_a159082_R1_H1_R1

