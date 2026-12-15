import OMAReductions.R_oeis_a090086_R1
import Mathlib
/-!
# Avoiding all prime factors of a prescribed base before product extraction

The analytic input is isolated in H1. It is the prime set in the proof of Theorem 5.1
of Alford, Granville and Pomerance, *There are infinitely many Carmichael numbers*,
https://dms.umontreal.ca/~andrew/PDF/carmichael.pdf, pp. 3, 15-16.
Take E = 1/2, B = 1/4, epsilon = 1/16, theta = 2, delta = 1/8.
With y = (64 log r)^(8/9) we have x = r^64. Their (5.7) gives at least x^(3/32)
primes in P', hence at least r^6. By (5.4) and Theorem 1.2, exp(6y) < r eventually
suffices for a nonempty product-one subsequence modulo L, even with repeated residues.

The remaining steps are elementary and uniform in the base n. Delete all primes
dividing n, take product-one subsets in TWO disjoint blocks to ensure compositeness,
and combine the resulting congruences. No information on twin primes is needed.
-/

namespace OMA.R_oeis_a090086_R1_H1_R1
open Finset

def H1 : Prop :=
  ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ (k L : ℕ) (P : Finset ℕ),
    k.Coprime L ∧ r^6 ≤ P.card ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ r^64 ∧ p ≡ 1 [MOD k] ∧ p-1 ∣ k*L) ∧
    ∀ S ⊆ P, S.card = r → ∃ T ⊆ S, T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let r := Nat.sqrt (Nat.log 2 n)
    65536 ≤ r → Nat.log 2 n + 2*r ≤ r^6 ∧ (r^64)^(2*r) < n

def H3 : Prop :=
  ∀ (n r k L : ℕ) (P : Finset ℕ), 0 < n → k.Coprime L →
    Nat.log 2 n + 2*r ≤ P.card →
    (∀ p ∈ P, p.Prime ∧ p ≡ 1 [MOD k]) →
    (∀ S ⊆ P, S.card = r → ∃ T ⊆ S, T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]) →
    ∃ U ⊆ P, 2 ≤ U.card ∧ U.card ≤ 2*r ∧ (∀ p ∈ U, ¬p ∣ n) ∧
      (∏ p ∈ U, p) ≡ 1 [MOD k*L]

def H4 : Prop :=
  ∀ (n M X d : ℕ) (U : Finset ℕ), 1 ≤ X → X^d < n →
    2 ≤ U.card → U.card ≤ d →
    (∀ p ∈ U, p.Prime ∧ p ≤ X ∧ ¬p ∣ n ∧ p-1 ∣ M) →
    (∏ p ∈ U, p) ≡ 1 [MOD M] →
    ∃ m : ℕ, 1 < m ∧ m < n ∧ ¬m.Prime ∧ n^(m-1) % m = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a090086_R1.H1 := by
  rintro ⟨R, pools⟩ size select korselt
  let A := max 65536 R
  refine ⟨2^(A*A), ?_⟩
  intro p hp _ _
  let n := p+1
  let r := Nat.sqrt (Nat.log 2 n)
  have hr : A ≤ r := Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide)
    (show 2^(A*A) ≤ n from hp.trans (Nat.le_succ p)))
  have hbig := (le_max_left 65536 R).trans hr
  obtain ⟨k,L,P,hkl,hP,primes,one⟩ := pools r ((le_max_right 65536 R).trans hr)
  obtain ⟨enough, small⟩ := size n (Nat.succ_pos p) hbig
  obtain ⟨U,hu,hlo,hhi,avoid,prod⟩ := select n r k L P (Nat.succ_pos p) hkl
    (enough.trans hP) (fun q hq => ⟨(primes q hq).1, (primes q hq).2.2.1⟩) one
  apply korselt n (k*L) (r^64) (2*r) U (by exact Nat.one_le_pow _ _ (by omega))
    small hlo hhi _ prod
  intro q hq
  obtain ⟨a,b,_,d⟩ := primes q (hu hq)
  exact ⟨a,b,avoid q hq,d⟩

end OMA.R_oeis_a090086_R1_H1_R1
