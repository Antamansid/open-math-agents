import OMAReductions.R_oeis_a066023_R1_H2_R2

import Mathlib

/-! Seven residue classes and a finite lift test for the interior seventh-power problem. -/
namespace SeventhSieve
theorem lifts : ∀ n m q : ℕ, n^7+1 ∣ m^7+1 → m < n^3 → q.Prime →
    q ∣ n^7+1 → ¬ q ∣ n+1 → ∃ i < 7, ∃ j ≤ n^3/q, m = ((q-1)*((q-1)*n)^i)%q + q*j := by
  intro n m q div small prime hq non
  let : Fact q.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have root (x : ℕ) (h : q ∣ x^7+1) : (-(x:ZMod q))^7 = 1 := by
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at H
    linear_combination -H
  have ne : -(n:ZMod q) ≠ 1 := by
    intro eq
    apply non
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -eq
  have prim : IsPrimitiveRoot (-(n:ZMod q)) 7 := by
    rw [← orderOf_eq_prime (root n hq) ne]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨i,hi,eq⟩ := prim.eq_pow_of_pow_eq_one (root m (hq.trans div))
  have neg : ((q-1:ℕ):ZMod q) = -1 := by
    rw [Nat.cast_sub prime.one_le,ZMod.natCast_self,Nat.cast_one,zero_sub]
  have E : (m:ZMod q) = (((q-1)*((q-1)*n)^i : ℕ):ZMod q) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,neg,neg_one_mul,neg_one_mul,eq,neg_neg]
  have R := (ZMod.natCast_eq_natCast_iff _ _ _).mp E
  refine ⟨i,hi,m/q,Nat.div_le_div_right small.le,?_⟩
  rw [← show m % q = _ from R]
  exact (Nat.mod_add_div _ _).symm

end SeventhSieve

theorem OMA.solution : OMA.R_oeis_a066023_R1_H2_R2.H1 := SeventhSieve.lifts
