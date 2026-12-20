import OMAReductions.R_oeis_a047949_R1
import Mathlib

/-! A fourth-root sieve for prime complements.

Use all prime indices p up to 2n−2 and write y = 2n−p.
Keep the complements with least prime factor above the fourth root
of y. H2 asks for more than a third to have odd multiplicity,
while H3 permits at most a third to have a factor up to the cube
root. Both statistics are convolutions against fixed masks.
Only H1 and the implication are elementary. -/
namespace OMA.R_oeis_a047949_R1_H2_R2
open Finset

def H1 : Prop := ∀ y : ℕ, 1 < y → Odd y.primeFactorsList.length →
    ¬ y.Prime → y.minFac^3 ≤ y

def H2 : Prop := ∀ n : ℕ, 1001 < n →
    let S := (Icc 2 (2*n-2)).filter (fun p =>
      p.Prime ∧ (2*n-p) < (2*n-p).minFac^4)
    S.card < 3*(S.filter (fun p => Odd (2*n-p).primeFactorsList.length)).card

def H3 : Prop := ∀ n : ℕ, 1001 < n →
    let S := (Icc 2 (2*n-2)).filter (fun p =>
      p.Prime ∧ (2*n-p) < (2*n-p).minFac^4)
    3*(S.filter (fun p => (2*n-p).minFac^3 ≤ 2*n-p)).card ≤ S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a047949_R1.H2 := by
  intro small parity band n _ hn
  let S := (Icc 2 (2*n-2)).filter (fun p =>
    p.Prime ∧ (2*n-p) < (2*n-p).minFac^4)
  have hc : ¬ (S.filter (fun p => Odd (2*n-p).primeFactorsList.length)) ⊆
      (S.filter (fun p => (2*n-p).minFac^3 ≤ 2*n-p)) := by
    intro sub
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 3 (card_le_card sub)).trans
      (band n hn))) (parity n hn)
  obtain ⟨p,hp,hno⟩ := not_subset.mp hc
  obtain ⟨hs,ho⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp hs
  have hh := (mem_Icc.mp hi).2
  have hq : (2*n-p).Prime := by
    by_contra h
    exact hno (mem_filter.mpr ⟨hs,small _ (by omega) ho h⟩)
  by_cases h : p ≤ n
  · exact ⟨n-p,by omega,by rwa [show n-(n-p)=p by omega],
      by rwa [show n+(n-p)=2*n-p by omega]⟩
  exact ⟨p-n,by omega,by rwa [show n-(p-n)=2*n-p by omega],
    by rwa [show n+(p-n)=p by omega]⟩

end OMA.R_oeis_a047949_R1_H2_R2
