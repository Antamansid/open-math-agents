import OMAReductions.R_oeis_a202996_R1
import Mathlib

/-! A quadratic congruence covering problem using only primes below p.

For each prime r below p remove the primes q below p whose square
is congruent to either neighbor of the square of p modulo r.
The first step identifies the whole complement, not only its nonemptiness.
Both twin candidates are above p and below its square even at the
endpoints q = 2 and q = p-1. Thus this sieve has no prime exceptions.
The remaining issue is the overlap of the forbidden sets. -/

namespace OMA.R_oeis_a202996_R1_H2_R1
open Finset

def H1 : Prop := ∀ p : ℕ, 4 ≤ p →
    let P := p.primesBelow
    (P.filter fun q => (p^2-q^2-1).Prime ∧ (p^2-q^2+1).Prime) =
      P \ (P.biUnion fun r => P.filter fun q =>
        q^2 ≡ p^2-1 [MOD r] ∨ q^2 ≡ p^2+1 [MOD r])

def H2 : Prop := ∀ n : ℕ, 100 < n →
    let p := Nat.nth Nat.Prime (n-1)
    let P := p.primesBelow
    (P.biUnion fun r => P.filter fun q =>
      q^2 ≡ p^2-1 [MOD r] ∨ q^2 ≡ p^2+1 [MOD r]).card < P.card

theorem main : H1 → H2 → OMA.R_oeis_a202996_R1.H2 := by
  intro eq lt n hn
  let p := Nat.nth Nat.Prime (n-1)
  have h : n-1 ≤ p := Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
  have hp : 4 ≤ p := by omega
  obtain ⟨q,hq,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt n hn)
  have hh := eq p hp
  dsimp only at hh
  have hm := Finset.mem_sdiff.mpr ⟨hq,hc⟩
  rw [← hh] at hm
  exact ⟨q,(Nat.mem_primesBelow.mp hq).2,(Finset.mem_filter.mp hm).2⟩

end OMA.R_oeis_a202996_R1_H2_R1
