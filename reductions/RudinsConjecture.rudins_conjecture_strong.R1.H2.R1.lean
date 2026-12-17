import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1
import Mathlib

/-! A logarithmic bound using sign vectors on the prime powers of q.
The test for excluding q is independent of the starting term a.
It applies in particular to very large q with few prime divisors. -/

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1

open RudinsConjecture Real

/-- A weighted second-moment obstruction valid for any prefix. -/
def H1 : Prop :=
  ∀ N q a : ℕ, 0<N → IsNontrivial q a →
    let m : ℝ := Q N q a
    let d : ℝ := q.primeFactors.card + 1
    (m-d) * (log q)^2 ≤ d*m*(log (16*N))^2

/-- Only steps with enough prime factors relative to their size remain. -/
def H2 : Prop :=
  ∀ N q a : ℕ, 6≤N → IsNontrivial q a →
    let t : ℝ := (Q N 24 1:ℝ) + 1
    let d : ℝ := q.primeFactors.card + 1
    (t-d) * (log q)^2 ≤ d*t*(log (16*N))^2 → Q N q a ≤ Q N 24 1

theorem main : H1 → H2 → OMA.R_RudinsConjecture_rudins_conjecture_strong_R1.H2 := by
  intro moment remain N hN
  unfold Qmax
  apply csSup_le
  · exact ⟨_,24,1,isNontrivial_24_1,rfl⟩
  rintro _ ⟨q,a,hqa,rfl⟩
  by_contra! h
  let m : ℝ := Q N q a
  let t : ℝ := (Q N 24 1:ℝ)+1
  let d : ℝ := q.primeFactors.card+1
  have ht : t ≤ m := by
    unfold t m
    exact_mod_cast (show Q N 24 1 + 1 ≤ Q N q a from h)
  have hm : 0 < m := lt_of_lt_of_le (by unfold t;positivity) ht
  have hb : (m-d)*(log q)^2 ≤ d*m*(log (16*N))^2 := moment N q a (by omega) hqa
  apply (not_le_of_gt h)
  apply remain N q a hN hqa
  change (t-d)*(log q)^2 ≤ d*t*(log (16*N))^2
  have hu := mul_le_mul_of_nonneg_right ht (show 0 ≤ d*(log q)^2 by unfold d;positivity)
  have hv := mul_le_mul_of_nonneg_left hb (show 0 ≤ t by unfold t;positivity)
  apply le_of_mul_le_mul_left _ hm
  linarith only [hu,hv]

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1
