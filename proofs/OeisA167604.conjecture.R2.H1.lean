import OMAReductions.R_OeisA167604_conjecture_R2
import Mathlib
/-! Product amplification for almost simultaneous quadratic residues. -/
namespace ChuaProducts
open Finset

theorem amplify (A P : Finset ℕ) (k U : ℕ)
    (hA : ∀ r ∈ A, Odd r)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ p ≤ U ∧
      (A.filter (fun (r : ℕ) => jacobiSym (r : ℤ) p ≠ 1)).card ≤ 4 * U)
    (hbig : 16 * k * U ≤ A.card) :
    (↑(P.card.choose k) : ℤ) * (A.card : ℤ)^2 ≤
      4 * ∑ m ∈ range (U^k+1), (∑ r ∈ A, jacobiSym m r)^2 := by
  let f (S : Finset ℕ) := ∏ p ∈ S, p
  let E (p : ℕ) := A.filter (fun r : ℕ => jacobiSym (r : ℤ) p ≠ 1)
  have terms (S : Finset ℕ) (hS : S ∈ P.powersetCard k) :
      (A.card : ℤ)^2 ≤ 4 * (∑ r ∈ A, jacobiSym (f S) r)^2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    let bad := S.biUnion E
    have bd : 4 * bad.card ≤ A.card := by
      have h := card_biUnion_le_card_mul S E (4*U) (fun p hp => (hP p (sub hp)).2.2.2)
      rw [sz] at h
      exact (Nat.mul_le_mul_left 4 h).trans (by rw [show 4 * (k * (4*U)) = 16*k*U by ring]; exact hbig)
    have good (r : ℕ) (hr : r ∈ A) (hn : r ∉ bad) : jacobiSym (f S) r = 1 := by
      have allGood : ∀ p ∈ S, jacobiSym (p : ℤ) r = 1 := by
        intro p hp
        rw [jacobiSym.quadratic_reciprocity_one_mod_four (hP p (sub hp)).2.1 (hA r hr)]
        by_contra h
        exact hn (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hr,h⟩⟩)
      change jacobiSym (↑(∏ p ∈ S, p) : ℤ) r = 1
      clear hn bd sub sz bad hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hn ih =>
        rw [prod_insert hn, Nat.cast_mul, jacobiSym.mul_left, allGood p (mem_insert_self _ _),
          one_mul]
        exact ih fun q hq => allGood q (mem_insert_of_mem hq)
    have l : ∑ r ∈ A, (1 - 2 * (if r ∈ bad then 1 else 0) : ℤ) ≤
        ∑ r ∈ A, jacobiSym (f S) r := by
      refine sum_le_sum ?_
      intro r hr
      by_cases h : r ∈ bad
      · rw [if_pos h]
        rcases jacobiSym.trichotomy (f S) r with hh|hh|hh <;> omega
      · rw [if_neg h, good r hr h]; norm_num
    rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.smul_one_eq_cast,
      ← sum_filter, sum_const, Nat.smul_one_eq_cast] at l
    have small : (A.filter (· ∈ bad)).card ≤ bad.card :=
      card_le_card (fun r hr => (mem_filter.mp hr).2)
    have l2 : (A.card:ℤ) ≤ 2 * ∑ r ∈ A, jacobiSym (f S) r := by omega
    nlinarith only [sq_nonneg ((A.card:ℤ) - 2 * ∑ r ∈ A, jacobiSym (f S) r),
      mul_nonneg (show (0:ℤ) ≤ A.card by positivity) (sub_nonneg.mpr l2)]
  have inj : Set.InjOn f (↑(P.powersetCard k) : Set (Finset ℕ)) := by
    have re (S : Finset ℕ) (hS : S ∈ P.powersetCard k) : (f S).primeFactors = S :=
      Nat.primeFactors_prod fun p hp => (hP p ((mem_powersetCard.mp hS).1 hp)).1
    intro S hS T hT eq
    exact (re S hS).symm.trans ((congrArg Nat.primeFactors eq).trans (re T hT))
  have sub : (P.powersetCard k).image f ⊆ range (U^k+1) := by
    intro m hm
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    have h : f S ≤ ∏ _p ∈ S, U :=
      prod_le_prod' (fun p hp => (hP p (sub hp)).2.2.1)
    rw [prod_const,sz] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  let F (m : ℕ) := (∑ r ∈ A, jacobiSym m r)^2
  have h := sum_le_sum_of_subset_of_nonneg (f := F) sub (fun m _ _ => sq_nonneg _)
  rw [sum_image inj] at h
  have t := sum_le_sum terms
  rw [sum_const,card_powersetCard,nsmul_eq_mul,← mul_sum] at t
  exact t.trans (mul_le_mul_of_nonneg_left h (by decide))

end ChuaProducts

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R2.H1 := ChuaProducts.amplify
