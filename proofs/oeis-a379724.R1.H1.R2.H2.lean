import OMAReductions.R_oeis_a379724_R1_H1_R2
import Mathlib

/-!
Square almost-perfect numbers and restrictions on exponent divisors.
The Jacobi-symbol obstruction for odd almost-perfect numbers appears
in aiViXra 2610.0070, Lemma 11.18. We use it for all squares and
test every divisor of the length of a prime-power geometric sum.
-/
namespace SquareSigma
open ArithmeticFunction Finset

theorem divisor {x m : ℕ} (hx : x ≠ 0) (hd : m ∣ 2*x^2-1) :
    m%8=1 ∨ m%8=7 := by
  have ht : 0 < x^2 := by positivity
  have hm := (Nat.odd_iff.mpr (by omega : (2*x^2-1)%2=1)).of_dvd_nat hd
  have hc : 1 ≡ 2*x^2 [MOD m] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
  have hi : (1:ℤ) ≡ 2*(x:ℤ)^2 [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa using Nat.modEq_iff_dvd.mp hc
  have h := jacobiSym.mod_left' (b := m) hi
  rw [jacobiSym.one_left,jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_two hm,
    ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by have := Nat.odd_iff.mp hm; omega)] at h
  by_contra hn
  rw [if_neg hn] at h
  nlinarith [sq_nonneg (jacobiSym x m)]

theorem geom {d e : ℕ} (p : ℕ) (h : d ∣ e) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range e, p^i := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add]
    refine dvd_add ih ?_
    simp only [pow_add, ← mul_sum]
    exact dvd_mul_left _ _

theorem part {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑ i ∈ range (n.factorization p+1), p^i) ∣ sigma 1 n := by
  rw [← sigma_one_apply_prime_pow hp]
  have h := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  have he := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  rw [Nat.ordProj_mul_ordCompl_eq_self] at he
  rw [he]
  exact dvd_mul_right _ _

theorem period {p : ℕ} (hp : Odd p) (j : ℕ) :
    (∑ i ∈ range (2*j+1), p^i) ≡ 1+j*(1+p) [MOD 8] := by
  have h2 : p^2 ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    have := Nat.odd_iff.mp hp
    have he : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases he with h|h|h|h <;> rw [h]
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega, sum_range_succ,sum_range_succ,
      pow_succ p (2*j+1),pow_succ p (2*j),pow_mul]
    have h0 : (p^2)^j ≡ 1 [MOD 8] := by simpa using h2.pow j
    have h1 : (p^2)^j*p ≡ p [MOD 8] := by simpa using h0.mul_right p
    have h3 : (p^2)^j*p*p ≡ 1 [MOD 8] :=
      (h1.mul_right p).trans (by simpa [pow_two] using h2)
    convert (ih.add h1).add h3 using 1
    ring

theorem restrictions {x p d : ℕ} (hx : x ≠ 0) (hp : p.Prime) (ho : Odd p)
    (hs : sigma 1 (x^2) = 2*x^2-1) (hd : d ∣ (x^2).factorization p + 1) :
    (p%8=1 → d%8=1 ∨ d%8=7) ∧ (p%8=3 → d%8=1 ∨ d%8=5) ∧
    (p%8=5 → d%8=1 ∨ d%8=3) := by
  have he : Odd ((x^2).factorization p+1) := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact ⟨_,rfl⟩
  have hdiv := (geom p hd).trans (part (pow_ne_zero 2 hx) hp)
  rw [hs] at hdiv
  have h := divisor hx hdiv
  obtain ⟨j,rfl⟩ := he.of_dvd_nat hd
  rw [show (∑ i ∈ range (2*j+1), p^i)%8 = (1+j*(1+p))%8 from period ho j] at h
  have hh : 1+j*(1+p) ≡ 1+j*(1+p%8) [MOD 8] :=
    ((Nat.mod_modEq _ 8).symm.add_left 1).mul_left j |>.add_left 1
  unfold Nat.ModEq at hh
  rw [hh] at h
  refine ⟨?_,?_,?_⟩ <;> intro heq <;> rw [heq] at h <;> omega

end SquareSigma

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R2.H2 := by
  intro x hx hs p d hp ho hd
  exact SquareSigma.restrictions hx hp ho (by rwa [ArithmeticFunction.sigma_one_apply]) hd
