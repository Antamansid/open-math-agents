import OMAReductions.R_mo_275054_R1_H3_R2
import Mathlib

/-!
For B ⊆ [1,n] supported on P, put M = ∏ B and Q = ∏ P.
Then M divides n! and for every positive integer x we have
M^x ∣ (x!)^(4n) Q^n. Indeed a small prime p ≤ x occurs at least
x/(2p) times in x! and at most 2n/p times in n!, while every
larger prime occurs at most n/x times in n!.

Take x = r(|P|+1) and assume x^(4r) ≤ n. This gives M^r ≤ n^(2n).
Apply this estimate to the part of B above √n and count the rest directly.
-/

open Finset

namespace SparseOrderCount

private theorem scale {x n p : ℕ} (hp : p.Prime) (hx : p ≤ x) :
    x * n.factorial.factorization p ≤ 4*n * x.factorial.factorization p := by
  have two := hp.two_le
  have high : n.factorial.factorization p * (p-1) ≤ n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp
      (Nat.factorization_factorial_le_div_pred hp n)
  have low : x / p ≤ x.factorial.factorization p := by
    have d := Nat.factorial_dvd_factorial (Nat.mul_div_le x p)
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr d p
    rw [Nat.factorization_factorial_mul hp] at h
    omega
  have one : 1 ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  have left : x ≤ p * (2 * x.factorial.factorization p) :=
    (Nat.lt_mul_div_succ x hp.pos).le.trans (Nat.mul_le_mul_left _ (by omega))
  have right : p * n.factorial.factorization p ≤ 2*n := by
    calc
      _ ≤ (2*(p-1)) * n.factorial.factorization p :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (n.factorial.factorization p * (p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ high
  calc
    _ ≤ p * (2 * x.factorial.factorization p) * n.factorial.factorization p :=
      Nat.mul_le_mul_right _ left
    _ = (p * n.factorial.factorization p) * (2 * x.factorial.factorization p) := by ring
    _ ≤ 2*n * (2 * x.factorial.factorization p) := Nat.mul_le_mul_right _ right
    _ = _ := by ring

private theorem product_dvd {n x M Q : ℕ} (hm : M ≠ 0) (hq : Q ≠ 0)
    (div : M ∣ n.factorial) (support : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ Q) :
    M^x ∣ x.factorial^(4*n) * Q^n := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm)
    (mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (pow_ne_zero _ hq))).mp
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (pow_ne_zero _ hq),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · have le := (Nat.factorization_le_iff_dvd hm (Nat.factorial_ne_zero _)).mpr div p
    by_cases small : p ≤ x
    · exact (Nat.mul_le_mul_left x le).trans ((scale hp small).trans (Nat.le_add_right _ _))
    by_cases h : p ∣ M
    · have hq' := hp.factorization_pos_of_dvd hq (support p hp h)
      have two := hp.two_le
      have h' : n.factorial.factorization p * (p-1) ≤ n :=
        (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp
          (Nat.factorization_factorial_le_div_pred hp n)
      calc
        _ ≤ (p-1) * n.factorial.factorization p := Nat.mul_le_mul (by omega) le
        _ ≤ n := by rwa [mul_comm]
        _ ≤ n * Q.factorization p := Nat.le_mul_of_pos_right _ hq'
        _ ≤ _ := Nat.le_add_left _ _
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem range_prod (n : ℕ) : (∏ i ∈ Icc 1 n, i) = n.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one]
  symm
  refine prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    omega
  · intro i hi
    obtain ⟨h,h'⟩ := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

private theorem upper {M Q n x r k : ℕ} (hn : 1 < n) (hx : 0 < x)
    (div : M^x ∣ x.factorial^(4*n) * Q^n) (qpos : 0 < Q)
    (small : x^(4*r) ≤ n) (qle : Q ≤ n^k) (kr : k*r ≤ x) :
    M^r ≤ n^(2*n) := by
  have t := Nat.le_of_dvd (by positivity) div
  have u := t.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.factorial_le_pow x) (4*n))
    (Nat.pow_le_pow_left qle n))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hx.ne').mp
  calc
    _ = (M^x)^r := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((x^x)^(4*n) * (n^k)^n)^r := Nat.pow_le_pow_left u _
    _ = (x^(4*r))^(x*n) * n^(k*r*n) := by
      rw [mul_pow]
      simp only [← pow_mul]
      ring_nf
    _ ≤ n^(x*n) * n^(x*n) := Nat.mul_le_mul (Nat.pow_le_pow_left small _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n kr))
    _ = _ := by rw [← pow_add, ← pow_mul]; ring_nf

end SparseOrderCount

open SparseOrderCount

theorem OMA.solution : OMA.R_mo_275054_R1_H3_R2.H1 := by
  intro n r hn hr B P sub bounds support small
  let x := r * (P.card+1)
  let A := B.filter (fun m => n ≤ m^2)
  let L := B.filter (fun m => ¬ n ≤ m^2)
  have size : A.card + L.card = B.card := card_filter_add_card_filter_not _
  have hx : 0 < x := by dsimp [x]; positivity
  have sq : r^2 ≤ n := by
    have le : r ≤ x := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_le_pow_left le 2).trans
      ((Nat.pow_le_pow_right hx (by omega : 2 ≤ 4*r)).trans small)
  have few : L.card * r ≤ n := by
    apply (Nat.le_div_iff_mul_le hr).mp
    have sl : L ⊆ Icc 1 (n/r) := by
      intro m hm
      obtain ⟨mb,lt⟩ := mem_filter.mp hm
      refine mem_Icc.mpr ⟨(mem_Icc.mp (sub mb)).1,(Nat.le_div_iff_mul_le hr).mpr ?_⟩
      rcases le_total m r with h|h
      · exact (Nat.mul_le_mul_right r h).trans (by simpa [pow_two] using sq)
      · exact (Nat.mul_le_mul_left m h).trans (by rw [← pow_two]; omega)
    simpa using card_le_card sl
  have ss : A ⊆ B := filter_subset _ _
  let M := ∏ m ∈ A, m
  let Q := ∏ p ∈ P, p
  have pos : 0 < M := prod_pos (fun m hm => (mem_Icc.mp (sub (ss hm))).1)
  have qp : 0 < Q := prod_pos (fun p hp => (bounds p hp).1)
  have fac : M ∣ n.factorial := by
    rw [← range_prod]
    exact prod_dvd_prod_of_subset _ _ (fun m => m) (ss.trans sub)
  have sup : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ Q := by
    intro p hp h
    obtain ⟨m,hm,pm⟩ := (hp.prime.dvd_finsetProd_iff (fun m => m)).mp h
    exact dvd_prod_of_mem (fun i => i) (support m (ss hm) p hp pm)
  have qle : Q ≤ n^P.card := by
    simpa using (prod_le_prod' (s := P) (f := fun i => i) (g := fun _ => n)
      (fun p hp => (bounds p hp).2))
  have kr : P.card * r ≤ x := by dsimp [x]; nlinarith
  have hi := upper hn hx (product_dvd pos.ne' qp.ne' fac sup) qp small qle kr
  have lo : n^A.card ≤ M^2 := by
    have u := prod_le_prod' (s := A) (f := fun _ => n) (g := fun m => m^2)
      (fun m hm => (mem_filter.mp hm).2)
    simpa [M,prod_pow] using u
  have big : A.card*r ≤ 4*n := by
    apply (pow_le_pow_iff_right₀ hn).mp
    calc
      _ = (n^A.card)^r := pow_mul _ _ _
      _ ≤ (M^2)^r := Nat.pow_le_pow_left lo _
      _ = (M^r)^2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n^(2*n))^2 := Nat.pow_le_pow_left hi _
      _ = n^(4*n) := by rw [← pow_mul]; ring_nf
  rw [← size, mul_comm, add_mul]
  omega
