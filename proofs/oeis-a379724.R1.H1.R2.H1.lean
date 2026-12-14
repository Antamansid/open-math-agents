import OMAReductions.R_oeis_a379724_R1_H1_R2
import Mathlib
namespace SquareSigma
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


theorem square {n : ℕ} (hn : n ≠ 0)
    (he : ∀ p : ℕ, p.Prime → n.factorization p % 2 = 0) : ∃ x : ℕ, n = x^2 := by
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p/2),?_⟩
  rw [← prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hn).trans (prod_congr rfl ?_)
  intro p hp
  have := he p (Nat.prime_of_mem_primeFactors hp)
  rw [← pow_mul,show n.factorization p/2*2=n.factorization p by omega]

theorem shape {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) :
    (∃ x : ℕ, n=x^2) ∨ (∃ x : ℕ, n=2*x^2) := by
  have even (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : n.factorization p%2 = 0 := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    by_contra hb
    have hd := (geom p (show 2 ∣ n.factorization p+1 by omega)).trans (part hn hp)
    rw [show (∑ i ∈ range 2, p^i) = 1+p by simp [sum_range_succ]] at hd
    have := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    omega
  by_cases ht : n.factorization 2%2 = 0
  · left
    exact square hn (fun p hp => if h : p = 2 then h.symm ▸ ht else even p hp h)
  right
  have ev (p : ℕ) (hp : p.Prime) : (2*n).factorization p%2=0 := by
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn,Finsupp.add_apply]
    by_cases h : p=2
    · subst p
      rw [Nat.prime_two.factorization_self]
      omega
    · rw [Nat.prime_two.factorization,Finsupp.single_eq_of_ne h,zero_add]
      exact even p hp h
  obtain ⟨x,hx⟩ := square (by positivity) ev
  obtain ⟨y,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ x^2 from hx ▸ dvd_mul_right 2 n)
  exact ⟨y,by nlinarith⟩

end SquareSigma

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R2.H1 := by
  intro n hn ho
  exact SquareSigma.shape hn (by rwa [ArithmeticFunction.sigma_one_apply])
