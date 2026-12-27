import OMAReductions.R_oeis_a298398_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The integral lift, cyclotomic irreducibility, and a finite sieve.
The witnesses for the last part need not themselves be prime. -/

open Polynomial
namespace AffinePower

private lemma integral (k t : ℕ) :
    ∃ P : ℤ[X], P * 2 = (C (2*(t:ℤ)) * X + 1)^(2^k) + 1 := by
  induction k with
  | zero =>
    refine ⟨C (t:ℤ)*X + 1, ?_⟩
    rw [pow_zero,pow_one,map_mul,map_ofNat]
    ring
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨2*P*(P-1)+1, ?_⟩
    have e : (C (2*(t:ℤ)) * X + 1)^(2^k) = P*2-1 := by rw [hP]; ring
    rw [pow_succ 2 k, pow_mul, e]
    ring

private lemma irred (k t : ℕ) (ht : 0 < t) (P : ℤ[X])
    (idP : P * 2 = (C (2*(t:ℤ)) * X + 1)^(2^k) + 1) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  have cyc : Irreducible ((X : ℚ[X])^(2^k)+1) := by
    have h := cyclotomic.irreducible_rat (by positivity : 0 < 2^(k+1))
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two] at h
    simpa [Finset.sum_range_succ,add_comm] using h
  let _ : Invertible (2*(t:ℚ)) := invertibleOfNonzero (by positivity)
  have changeVar := cyc.map (algEquivCMulXAddC (2*(t:ℚ)) 1)
  have mapped : Irreducible ((C (2*(t:ℚ)) * X + 1)^(2^k) + 1) := by
    simpa [algEquivCMulXAddC_apply] using changeVar
  have hu : IsUnit (2:ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (C : ℚ →+* ℚ[X])
  apply (irreducible_mul_isUnit hu).mp
  have e := congrArg (Polynomial.map (Int.castRingHom ℚ)) idP
  simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_X, Polynomial.map_one,
    map_mul, map_ofNat, map_natCast] at e
  rw [e]
  simpa only [map_mul, map_ofNat, map_natCast] using mapped

private lemma avoid (P : ℤ[X]) (one : P.eval 0 = 1) (j p : ℕ) (hp : p.Prime)
    (div : p ∣ j) : ¬ (p:ℤ) ∣ P.eval (j:ℤ) := by
  have d : (j:ℤ) ∣ P.eval (j:ℤ) - 1 := by
    simpa only [one,sub_zero] using sub_dvd_eval_sub (j:ℤ) 0 P
  have h := dvd_trans (show (p:ℤ) ∣ (j:ℤ) by exact_mod_cast div) d
  intro e
  have h1 : (p:ℤ) ∣ 1 := by simpa using dvd_sub e h
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast h1))

end AffinePower

theorem OMA.solution : OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a t ht
  obtain ⟨P,hP⟩ := AffinePower.integral (a+1) t
  have val (j : ℕ) : P.eval (j:ℤ) * 2 = (2*(t:ℤ)*j+1)^(2^(a+1)) + 1 := by
    simpa using congrArg (Polynomial.eval (j:ℤ)) hP
  have one : P.eval 0 = 1 := by
    have h := val 0
    simp at h
    omega
  refine ⟨P,hP,one,AffinePower.irred _ _ ht _ hP,?_⟩
  intro B
  let j := (B+1)*B.factorial
  have hj : B < j := lt_of_lt_of_le (Nat.lt_succ_self B)
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos B))
  refine ⟨j,hj,?_,fun p hp le =>
    AffinePower.avoid P one j p hp (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) _)⟩
  have jp : 0 < j := by omega
  have greater : (1:ℤ) < 2*(t:ℤ)*j+1 := by
    have : (0:ℤ) < 2*(t:ℤ)*j := by positivity
    omega
  have h := one_lt_pow₀ greater (by positivity : 2^(a+1) ≠ 0)
  have := val j
  omega
