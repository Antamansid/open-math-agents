import OMAReductions.R_oeis_a234361_R1_H2_R1

import Mathlib
/-! Lucas criterion with two prime divisors of N-1. -/
namespace TotientCover
open Nat
theorem order_six : ∀ a b w : ℕ, 0 < a → 0 < b → (let N := 2^a*3^b+1
    let y := w^(2^(a-1)*3^(b-1)) % N
    y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1) → (2^a*3^b+1).Prime := by
  intro a b w ha hb h
  let N := 2^a*3^b+1
  let e := 2^(a-1)*3^(b-1)
  let y := w^e%N
  change y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1 at h
  have hn : 1 < N := by unfold N; exact Nat.lt_add_of_pos_left (by positivity)
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨hn⟩
  have mul : N-1=e*6 := by
    unfold N e
    rw [Nat.add_sub_cancel,← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,
      Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ,pow_succ]
    ring
  have val (j : ℕ) : ((w : ZMod N)^(e*j)).val = y^j%N := by
    rw [← Nat.cast_pow,ZMod.val_natCast,pow_mul,Nat.pow_mod]
  apply lucas_primality N (w : ZMod N)
  · apply ZMod.val_injective
    rw [mul,val,ZMod.val_one,h.1]
  intro q hq hd
  rw [mul] at hd
  have base : q ∣ 2^a * 3^b := by rw [← mul] at hd; exact hd
  intro eq
  have H := congrArg ZMod.val eq
  rw [mul,ZMod.val_one] at H
  rcases hq.dvd_mul.mp base with h₂|h₃
  · have eq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h₂)
    rw [eq2,show e*6/2=e*3 by omega,val] at H
    exact h.2.1 H
  · have eq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h₃)
    rw [eq3,show e*6/3=e*2 by omega,val] at H
    exact h.2.2 H
theorem order_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (2^a*3^b+1).Prime ↔ ∃ w : ℕ, let N := 2^a*3^b+1
    let y := w^(2^(a-1)*3^(b-1)) % N
    y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1 := by
  refine ⟨?_,fun ⟨w,h⟩ => order_six a b w ha hb h⟩
  intro hp
  let N := 2^a*3^b+1
  let e := 2^(a-1)*3^(b-1)
  have hn : 1 < N := hp.one_lt
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨hn⟩
  have mul : N-1=e*6 := by
    unfold N e
    rw [Nat.add_sub_cancel,← Nat.sub_add_cancel ha,← Nat.sub_add_cancel hb,
      Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ,pow_succ]
    ring
  obtain ⟨x,one,rest⟩ := reverse_lucas_primality N hp
  let y := x.val^e%N
  have val (j : ℕ) : (x^(e*j)).val = y^j%N := by
    have H : ((x.val : ℕ): ZMod N) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← H,← Nat.cast_pow,ZMod.val_natCast,pow_mul,Nat.pow_mod]
  refine ⟨x.val,?_,?_,?_⟩
  · rw [mul] at one
    exact (val 6).symm.trans (by rw [one,ZMod.val_one])
  · have ne := rest 2 Nat.prime_two (by rw [mul];exact dvd_mul_of_dvd_right (by decide) _)
    rw [mul,show e*6/2=e*3 by omega] at ne
    intro he
    exact ne (ZMod.val_injective N ((val 3).trans (he.trans (by rw [ZMod.val_one]))))
  · have ne := rest 3 Nat.prime_three (by rw [mul];exact dvd_mul_of_dvd_right (by decide) _)
    rw [mul,show e*6/3=e*2 by omega] at ne
    intro he
    exact ne (ZMod.val_injective N ((val 2).trans (he.trans (by rw [ZMod.val_one]))))
end TotientCover

theorem OMA.solution : OMA.R_oeis_a234361_R1_H2_R1.H1 := TotientCover.order_iff
