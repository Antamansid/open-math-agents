import OMAReductions.R_oeis_a090086_R1_H1_R1

import Mathlib

open Finset

theorem prime_product_dvd (U : Finset ℕ) (z : ℕ) (h : ∀ p ∈ U, Nat.Prime p ∧ p ∣ z) :
    (∏ p ∈ U, p) ∣ z := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have pp := h p (mem_insert_self _ _)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ pp.2 (ih fun q hq => h q (mem_insert_of_mem hq))
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes pp.1 (h q (mem_insert_of_mem hq)).1).mpr
      (fun he => hp (he.symm ▸ hq))

theorem transfer : ∀ (n M X d : ℕ) (U : Finset ℕ), 1 ≤ X → X^d < n →
    2 ≤ U.card → U.card ≤ d →
    (∀ p ∈ U, p.Prime ∧ p ≤ X ∧ ¬p ∣ n ∧ p-1 ∣ M) →
    (∏ p ∈ U, p) ≡ 1 [MOD M] →
    ∃ m : ℕ, 1 < m ∧ m < n ∧ ¬m.Prime ∧ n^(m-1) % m = 1 := by
  intro n M X d U hx hN hlo hhi data key
  let m := ∏ p ∈ U, p
  have ps : ∀ p ∈ U, Nat.Prime p := fun p hp => (data p hp).1
  have hfac : m.primeFactors = U := Nat.primeFactors_prod ps
  have hm : 1 < m := by
    by_contra! h
    rw [← hfac] at hlo
    interval_cases m <;> simp at hlo
  have small : m < n := by
    calc
      _ ≤ ∏ _p ∈ U, X := prod_le_prod' fun p hp => (data p hp).2.1
      _ = X^U.card := prod_const _
      _ ≤ X^d := Nat.pow_le_pow_right hx hhi
      _ < n := hN
  have comp : ¬ m.Prime := by
    intro h
    rw [← hfac, h.primeFactors, card_singleton] at hlo
    omega
  have div : M ∣ m-1 := (Nat.modEq_iff_dvd' hm.le).mp key.symm
  have pos : 1 ≤ n^(m-1) := Nat.one_le_pow _ _ (by omega)
  have he : 1 ≡ n^(m-1) [MOD m] := by
    apply (Nat.modEq_iff_dvd' pos).mpr
    apply prime_product_dvd
    intro p hp
    obtain ⟨pp,_,hnd,hd⟩ := data p hp
    refine ⟨pp, (Nat.modEq_iff_dvd' pos).mp ?_⟩
    obtain ⟨j,hj⟩ := hd.trans div
    have hu := Nat.ModEq.pow_card_sub_one_eq_one pp (pp.coprime_iff_not_dvd.mpr hnd).symm
    rw [hj, pow_mul]
    simpa using (hu.pow j).symm
  exact ⟨m,hm,small,comp,Eq.trans he.symm (Nat.mod_eq_of_lt hm)⟩

theorem OMA.solution : OMA.R_oeis_a090086_R1_H1_R1.H4 := transfer
