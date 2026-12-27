import OMAReductions.R_oeis_a291855_R1_H2_R2
import Mathlib
/-! Reduction of the exponent modulo the period. -/

namespace PeriodTest

open Polynomial
private abbrev R := Polynomial (ZMod 2)

private lemma geometric (x : R) (k : ℕ) : x-1 ∣ x^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-1 = (x^k-1)*x+(x-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

lemma sieve (n : ℕ) (hn : 7 ≤ n) (irr : Irreducible (X^n+X^2+1 : R))
    (m : ℕ) (hp : 0 < m) (hm : m < n) :
    IsCoprime (X^m-1 : R) (X^(n%m)+X^2+1) := by
  have cop : IsCoprime (X^m-1 : R) (X^n+X^2+1) := by
    apply IsCoprime.symm
    apply irr.coprime_iff_not_dvd.mpr
    intro dvd
    have ne : (X^m-1 : R) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hp (1:ZMod 2)
    have deg := natDegree_le_of_dvd dvd ne
    have ld : (X^n+X^2+1 : R).natDegree = n := by
      rw [← C_1, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      simpa using (by omega : 2 < n)
    have rd : (X^m-1 : R).natDegree = m := by rw [← C_1,natDegree_X_pow_sub_C]
    exact hm.not_ge (ld ▸ rd ▸ deg)
  obtain ⟨z,hz⟩ := geometric (X^m) (n/m)
  have ex : (X^n+X^2+1 : R) = (X^(n%m)+X^2+1) + (X^m-1)*(z*X^(n%m)) := by
    have split : (X^n : R) = (X^m)^(n/m) * X^(n%m) := by
      rw [← pow_mul,← pow_add,Nat.div_add_mod]
    rw [split,← mul_assoc,← hz]
    ring
  rw [ex] at cop
  exact cop.of_add_mul_left_right

lemma excluded (n : ℕ) (hn : 15 < n) (irr : Irreducible (X^n+X^2+1 : R)) :
    n % 15 ≠ 8 := by
  intro e
  have cop := sieve n (by omega) irr 15 (by decide) hn
  rw [e] at cop
  have two : (2:R) = 0 := by
    have h : (2:ZMod 2) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* R) h
  let g : R := X^4+X+1
  have a : g ∣ X^15-1 := by
    refine ⟨X^11+X^8+X^7+X^5+X^3+X^2+X+1, ?_⟩
    unfold g
    linear_combination -(X^12+X^11+X^9+X^8+X^7+X^6+X^5+X^4+X^3+X^2+X+1)*two
  have b : g ∣ X^8+X^2+1 := by
    refine ⟨g, ?_⟩
    unfold g
    linear_combination -(X^5+X^4+X)*two
  have unit := cop.isUnit_of_dvd' a b
  have deg : g.natDegree = 4 := by
    unfold g
    rw [← C_1, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  exact (by decide : (4:ℕ) ≠ 0) (deg.symm.trans (natDegree_eq_zero_of_isUnit unit))

end PeriodTest

theorem OMA.solution : OMA.R_oeis_a291855_R1_H2_R2.H2 := by
  intro n hn irr
  exact ⟨PeriodTest.excluded n hn irr, PeriodTest.sieve n (by omega) irr⟩
