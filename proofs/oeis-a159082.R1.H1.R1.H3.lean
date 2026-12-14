import OMAReductions.R_oeis_a159082_R1_H1_R1
import Mathlib

namespace SquareTail
open Finset

lemma splitDiv (c k : ℕ) (hc : 0 < c) (hk : c ≤ k) :
    (k^2+c).divisors.card = 2*((Icc 1 k).filter (fun d => d ∣ k^2+c)).card := by
  let n := k^2+c
  have hn : n ≠ 0 := by unfold n; positivity
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlow : k*k < n := by unfold n; nlinarith
  have hhigh : n < (k+1)*(k+1) := by unfold n; nlinarith
  let L := n.divisors.filter fun d => d ≤ k
  let H := n.divisors.filter fun d => ¬ d ≤ k
  have he : L = (Icc 1 k).filter (fun d => d ∣ k^2+c) := by
    ext d
    simp only [L,mem_filter,mem_Icc,Nat.mem_divisors]
    change (d ∣ n ∧ n ≠ 0) ∧ d ≤ k ↔ (1 ≤ d ∧ d ≤ k) ∧ d ∣ n
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hpos,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hn⟩,h.1.2⟩⟩
  have hdiv {d : ℕ} (h : d ∈ n.divisors) : n/d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp h).1,hn⟩
  have hinv {d : ℕ} (h : d ∈ n.divisors) : n/(n/d)=d :=
    Nat.div_div_self (Nat.mem_divisors.mp h).1 hn
  have hcard : L.card=H.card := by
    refine card_bij' (fun d _ => n/d) (fun d _ => n/d) ?_ ?_
      (fun d h => hinv (mem_filter.mp h).1) (fun d h => hinv (mem_filter.mp h).1)
    · intro d hd
      obtain ⟨h,hk⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hdiv h,fun a => ?_⟩
      have hh := Nat.mul_le_mul hk a
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1] at hh
      omega
    · intro d hd
      obtain ⟨h,hk⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hdiv h,?_⟩
      by_contra! hbig
      have hh := Nat.mul_le_mul (by omega : k+1 ≤ d) (show k+1 ≤ n/d from hbig)
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1] at hh
      omega
  have hsum : L.card+H.card=n.divisors.card :=
    card_filter_add_card_filter_not (s := n.divisors) (fun d => d ≤ k)
  rw [← he,two_mul]
  change n.divisors.card = _
  omega

theorem parity (c k : ℕ) (hc : 0 < c) (hk : c ≤ k) (hs : Squarefree (k^2+c))
    (ho : Odd ((Icc 1 k).filter (fun d => d ∣ k^2+c)).card) : (k^2+c).Prime := by
  let n := k^2+c
  have hn : n ≠ 0 := by unfold n; positivity
  have hcard : n.divisors.card = 2^n.primeFactors.card := by
    rw [Nat.card_divisors hn]
    calc
      _ = ∏ _p ∈ n.primeFactors, (2:ℕ) := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
        rw [Nat.factorization_eq_one_of_squarefree hs h1 h2]
      _ = _ := by simp
  have hd : n.divisors.card % 4 = 2 := by
    obtain ⟨j,hj⟩ := ho
    unfold n
    rw [splitDiv _ _ hc hk,hj]
    omega
  rw [hcard] at hd
  have hone : n.primeFactors.card = 1 := by
    by_contra! h
    rcases Nat.eq_zero_or_pos n.primeFactors.card with h0|h0
    · rw [h0] at hd; contradiction
    have := Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hone
  have hprime := (Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by simp [hp])).1
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hs
  rw [hp,prod_singleton] at hprod
  change n.Prime
  rwa [← hprod]

end SquareTail

theorem OMA.solution : OMA.R_oeis_a159082_R1_H1_R1.H3 := SquareTail.parity

