import OMAReductions.R_oeis_a159082_R1_H1_R1
import Mathlib

namespace SquareTail
open Finset

lemma spacing {c k l d e r : ℕ} (hc : 0 < c) (hkl : k < l)
    (hk : k^2+c = d^2*r) (hl : l^2+c = e^2*r) :
    k+c*k ≤ c*l := by
  have hr : 0 < r := by by_contra! h; rw [show r=0 by omega,mul_zero] at hk; omega
  have hde : d < e := by
    by_contra! h
    have := Nat.mul_le_mul_right r (Nat.pow_le_pow_left h 2)
    nlinarith
  have he : 0 < e := by omega
  have bound (x a : ℕ) (h : x^2+c=a^2*r) : x ≤ a*r := by
    have h1 := Nat.mul_le_mul_left (a^2*r) (show 1 ≤ r from hr)
    by_contra! hlt
    nlinarith only [h,h1,Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)]
  have step : k+e ≤ l+d := by
    have h1 := bound k d hk
    have h2 := bound l e hl
    have h3 := Nat.mul_le_mul_left (e-d) (Nat.add_le_add h1 h2)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hde.le
    rw [hi,Nat.add_sub_cancel_left] at h3
    rw [hi] at hl
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+l)
    rw [hi]
    nlinarith
  have det : k*e < l*d := by
    have h1 := congrArg (· * e^2) hk
    have h2 := congrArg (· * d^2) hl
    have h3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hde (by decide : 2 ≠ 0)) hc
    by_contra! h
    have h4 := Nat.pow_le_pow_left h 2
    nlinarith only [h1,h2,h3,h4]
  have h1 := Nat.mul_le_mul_right (l*d+k*e) (show k*e+1 ≤ l*d from det)
  have h2 := congrArg (· * e^2) hk
  have h3 := congrArg (· * d^2) hl
  have h4 := Nat.mul_le_mul_right d hkl.le
  have h5 := Nat.mul_le_mul_right (c*(e+d)) step
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < e+d)
  nlinarith only [h1,h2,h3,h4,h5]

theorem large (c N D Q : ℕ) (hc : 0 < c) (hN : 0 < N) (hD : 4*N^2+c ≤ D^2*Q)
    (S : Finset ℕ) (hS : ∀ k ∈ S, N ≤ k ∧ k < 2*N ∧
      ∃ d : ℕ, D ≤ d ∧ d^2 ∣ k^2+c) : S.card ≤ c*Q := by
  have rep (k : ℕ) (h : k ∈ S) : ∃ d r : ℕ, k^2+c=d^2*r ∧ r < Q := by
    obtain ⟨_,hk,d,hd,r,hr⟩ := hS k h
    refine ⟨d,r,hr,?_⟩
    by_contra! hq
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) hq
    nlinarith
  choose! d r H using rep
  let f (k : ℕ) := (c*k/N,r k)
  have sep (k l : ℕ) (hk : k ∈ S) (hl : l ∈ S) (eq : f k = f l) : ¬ k < l := by
    intro hlt
    have eq1 : c*k/N=c*l/N := congrArg Prod.fst eq
    have eq2 : r k=r l := congrArg Prod.snd eq
    have h := (H k hk).1
    rw [eq2] at h
    have hs := spacing hc hlt h (H l hl).1
    have hu := Nat.lt_mul_div_succ (c*l) hN
    rw [← eq1] at hu
    nlinarith [Nat.mul_div_le (c*k) N,(hS k hk).1]
  have hcard : S.card ≤ ((Ico c (2*c)) ×ˢ range Q).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hlo,hhi,_⟩ := hS k hk
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hN).mpr
        (Nat.mul_le_mul_left _ hlo),(Nat.div_lt_iff_lt_mul hN).mpr ?_⟩,
        mem_range.mpr (H k hk).2⟩
      nlinarith
    · intro k hk l hl eq
      exact le_antisymm (not_lt.mp (sep l k hl hk eq.symm)) (not_lt.mp (sep k l hk hl eq))
  simpa [two_mul] using hcard

end SquareTail

theorem OMA.solution : OMA.R_oeis_a159082_R1_H1_R1.H1 := SquareTail.large

