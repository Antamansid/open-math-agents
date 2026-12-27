import OMAReductions.R_oeis_a298398_R2
import Mathlib

/-! The base 3 works at every power-of-two index.
-- Credit: @zhoubobby, Left to Solve Desk note 1616876.
-/

open OMA.R_oeis_a298398_R2

theorem OMA.solution : OMA.R_oeis_a298398_R2.H1 := by
  intro a p hp hd
  obtain ⟨hne,h⟩ := odd_factor (b := 3) (n := 2^a) ⟨1,rfl⟩ hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hne.symm⟩
  have neg : (3:ZMod p)^(2*2^a) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr h
  have nz : (3:ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity)] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have dvd : orderOf (3:ZMod p) ∣ 2^(a+2) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (2:ℕ)^(a+2) = 2*2^a*2 by ring, pow_mul,neg,neg_one_sq]
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  have big : a+1 ≤ k := by
    by_contra! hsmall
    have low : orderOf (3:ZMod p) ∣ 2*2^a := by
      rw [eq,mul_comm,← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    exact ZMod.neg_one_ne_one (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp low))
  have s : 2*2^a ∣ p-1 := by
    apply dvd_trans _ (ZMod.orderOf_dvd_card_sub_one nz)
    rw [eq,mul_comm,← pow_succ]
    exact Nat.pow_dvd_pow _ big
  exact Nat.mod_eq_of_modEq ((Nat.modEq_iff_dvd' hp.one_le).mpr s).symm
    (by have : 0 < (2:ℕ)^a := by positivity
        omega)
