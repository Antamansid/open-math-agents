import OMAReductions.R_oeis_a121861_R1
import Mathlib

/-! A121861. The first 3998 rows starting at index 2 cover all
multiples of six through 1392. At 1398 those same rows give only
686 hits out of the required 699. For larger shifts use a lower
sieve on z < x ≤ z³. Every composite survivor is a product of two
primes above z, including prime squares. -/
namespace OMA.R_oeis_a121861_R1_H1_R1
open OMA.S_oeis_a121861 Finset
open scoped Classical

private theorem pair {x z : ℕ} (big : z<x) (hi : x≤z^3)
    (rough : ∀ p : ℕ, p.Prime → p∣x → z<p) (np : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z<p ∧ z<q ∧ p*q=x := by
  have two : 1<x := by
    by_cases h : z=0
    · simp [h] at hi;omega
    omega
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣x := Nat.minFac_dvd _
  have ps : z<p := rough p hp pd
  have eq : p*q=x := Nat.mul_div_cancel' pd
  have qs : p≤q := Nat.minFac_le_div (by omega) np
  refine ⟨p,q,hp,?_,ps,lt_of_lt_of_le ps qs,eq⟩
  by_contra nq
  have qt : 1<q := hp.one_lt.trans_le qs
  have rd : q.minFac ∣ x :=
    (Nat.minFac_dvd q).trans (show q∣x by rw [← eq]; exact dvd_mul_left _ _)
  have rs := rough q.minFac (Nat.minFac_prime (by omega)) rd
  have small : q.minFac^2 ≤ q := Nat.minFac_sq_le_self (by omega) nq
  have lt : z^2 < q := (Nat.pow_lt_pow_left rs (by decide : 2≠0)).trans_le small
  have contra : z^3 < x := by
    rw [← eq,show z^3=z*z^2 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ps.le) (Nat.mul_lt_mul_of_pos_left lt hp.pos)
  exact (not_lt_of_ge hi) contra

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, 0<k → 6∣k → k ≤ 1392 →
    k/2 ≤ ((Icc 2 3999).filter fun i => (partialSum a i+k+1).Prime).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, 1392<k → 6∣k →
    ∃ N z : ℕ,
      let f := fun i => partialSum a i+k+1
      let S := (Icc 2 N).filter fun i => z < f i ∧ f i ≤ z^3
      k/2 + (S.filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z<p ∧ z<q ∧ p*q=f i).card ≤
        (S.filter fun i => ∀ p : ℕ, p.Prime → p ∣ f i → z<p).card

theorem main : H1 → H2 → OMA.R_oeis_a121861_R1.H1 := by
  intro small tail a h k pos dv
  by_cases le : k ≤ 1392
  · exact ⟨3999,small a h k pos dv le⟩
  obtain ⟨N,z,ht⟩ := tail a h k (by omega) dv
  refine ⟨N,?_⟩
  let f := fun i => partialSum a i+k+1
  let S := (Icc 2 N).filter fun i => z < f i ∧ f i ≤ z^3
  let R := S.filter fun i => ∀ p : ℕ, p.Prime → p ∣ f i → z<p
  let B := S.filter fun i => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z<p ∧ z<q ∧ p*q=f i
  let A := (Icc 2 N).filter fun i => (f i).Prime
  change k/2 + B.card ≤ R.card at ht
  change k/2 ≤ A.card
  have sub : R ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hs,rough⟩ := mem_filter.mp hi
    obtain ⟨idx,big,bound⟩ := mem_filter.mp hs
    by_cases hp : (f i).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,pair big bound rough hp⟩)
  have := (card_le_card sub).trans (card_union_le A B)
  omega

end OMA.R_oeis_a121861_R1_H1_R1

