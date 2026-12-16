import OMAReductions.R_oeis_a006512_R3_H2_R3

import Mathlib
/-! An explicit squarefree truncation bound for rough numbers. -/
namespace RoughTail
open Finset

theorem telescope (X z y : ℕ) (hz : 0 < z) (hy : z ≤ y) :
    (∑ p ∈ Ioc z y, X / (p*p)) + X/y ≤ X/z := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have step : X/((y+1)*(y+1)) + X/(y+1) ≤ X/y := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < y)]
      rw [← Nat.div_div_eq_div_mul,add_mul]
      have h := Nat.div_mul_le_self (X/(y+1)) (y+1)
      have k := Nat.div_mul_le_self X (y+1)
      rw [mul_add,mul_one] at h k
      exact (Nat.add_le_add_right ((Nat.le_add_right _ _).trans h) _).trans
        (by rw [add_comm];exact k)
    rw [sum_Ioc_succ_top hy,add_assoc]
    exact (Nat.add_le_add_left step _).trans ih

theorem bad (z X : ℕ) (hz : 0 < z) :
    ((Ioc 0 X).filter fun n => (∀ p ∈ n.primeFactors, z < p) ∧ ¬Squarefree n).card ≤ X/z := by
  let A (p : ℕ) := (range (X+1)).filter fun n => n ≠ 0 ∧ p*p ∣ n
  have sub : ((Ioc 0 X).filter fun n => (∀ p ∈ n.primeFactors, z < p) ∧ ¬Squarefree n)
      ⊆ (Ioc z (z+X)).biUnion A := by
    intro n hn
    obtain ⟨hl,hr,hs⟩ := mem_filter.mp hn
    obtain ⟨hn0,hx⟩ := mem_Ioc.mp hl
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have d : p ∣ n := dvd_trans (dvd_mul_right p p) hd
    have hlo := hr p (Nat.mem_primeFactors.mpr ⟨hp,d,hn0.ne'⟩)
    have hhi := Nat.le_of_dvd hn0 d
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hlo,by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hn0.ne',hd⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have h := telescope X z (z+X) hz (by omega)
  simpa only [A, Nat.card_multiples'] using (Nat.le_of_add_right_le h)

theorem absorb (K z : ℕ) (hz : 2^(4*K+10) ≤ z) :
    K*(Nat.log 2 (z+1)+1)^2 ≤ z := by
  let m := Nat.log 2 (z+1)
  have hm : 4*K+10 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have grow (j : ℕ) (hj : 10 ≤ j) : j^3 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right (i^2) hi,
        Nat.mul_le_mul_right i hi, Nat.mul_le_mul_right i (show 1 ≤ i by omega)]
  have he : m^3 ≤ z+1 :=
    (grow m (by omega)).trans (Nat.pow_log_le_self _ (by omega))
  change K*(m+1)^2 ≤ z
  have h1 : (m+1)^2 ≤ 4*m^2 := by nlinarith
  have h2 := Nat.mul_le_mul_right (m^2) hm
  have h3 := Nat.mul_le_mul_left K h1
  nlinarith [show 1 ≤ m^2 by nlinarith]

theorem errorBound : ∀ K z : ℕ, 2^(4*K+10) ≤ z →
    K*(Nat.log 2 (z+1)+1)^2 * ((Ioc 0 (z^5)).filter fun n =>
      (∀ q ∈ n.primeFactors, z < q) ∧ ¬Squarefree n).card ≤ z^5 := by
  intro K z hz
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  exact (Nat.mul_le_mul (absorb K z hz) (bad z (z^5) pos)).trans (Nat.mul_div_le _ _)

end RoughTail

theorem OMA.solution : OMA.R_oeis_a006512_R3_H2_R3.H1 := RoughTail.errorBound
