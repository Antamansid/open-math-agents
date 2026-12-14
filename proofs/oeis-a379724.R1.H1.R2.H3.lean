import OMAReductions.R_oeis_a379724_R1_H1_R2
import Mathlib
namespace TwiceSigma
open ArithmeticFunction Finset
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


theorem twice {x : ℕ} (hx : x ≠ 0) (hs : sigma 1 (2*x^2) = 2*(2*x^2)-1) :
    ¬ 3 ∣ x ∧ ∀ d : ℕ, d ∣ (2*x^2).factorization 2 + 1 →
      Nat.Coprime x (2^d-1) := by
  have hc : Nat.Coprime x (2*(2*x^2)-1) := by
    refine Nat.Coprime.of_dvd_left (show x ∣ 2*(2*x^2) from
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) ?_
    exact (Nat.coprime_self_sub_right (show 1 ≤ 2*(2*x^2) by
      have : 0 < 2*(2*x^2) := by positivity
      omega)).mpr (by simp)
  have aux (d : ℕ) (hd : d ∣ (2*x^2).factorization 2+1) : Nat.Coprime x (2^d-1) := by
    have hh := (geom 2 hd).trans (part (by positivity) Nat.prime_two)
    rw [hs] at hh
    have he : (∑ i ∈ range d, 2^i) = 2^d-1 := by
      have h := geom_sum_mul_add (1 : ℕ) d
      simp only [one_add_one_eq_two, mul_one] at h
      omega
    rw [he] at hh
    exact Nat.Coprime.of_dvd_right hh hc
  refine ⟨?_,aux⟩
  have hd : 2 ∣ (2*x^2).factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : x^2 ≠ 0),
      Finsupp.add_apply,Nat.prime_two.factorization_self,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
    omega
  have h3 : Nat.Coprime x 3 := aux 2 hd
  exact fun h => (by decide : (3:ℕ) ≠ 1) (h3.symm.eq_one_of_dvd h)
end TwiceSigma

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R2.H3 := by
  intro x hx hs
  exact TwiceSigma.twice hx (by rwa [ArithmeticFunction.sigma_one_apply])
