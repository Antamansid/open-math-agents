import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R2

import Mathlib

/-! Bounding the number of nonsimple prime powers by squares and smaller bases. -/
namespace PowerPairs
open Finset
theorem exceptional : ∀ N : ℕ, 1 ≤ N →
    ((range (N+1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card ≤
      N.sqrt + Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1) := by
  intro N hn
  let L := Nat.log 2 N
  let B := 2^(L/3+1)
  let S := (Icc 1 N.sqrt).image (fun x : ℕ => x^2)
  let T := ((Icc 1 (L/2)) ×ˢ range B).image (fun u : ℕ × ℕ => u.2^(2*u.1+1))
  have small : S.card ≤ N.sqrt := card_image_le.trans (by simp)
  have short : T.card ≤ L/2*B := card_image_le.trans (by simp)
  refine (card_le_card ?_).trans ((card_union_le S T).trans (Nat.add_le_add small short))
  intro a ha
  obtain ⟨le,P,np⟩ := mem_filter.mp ha
  have H := Nat.le_of_lt_succ (mem_range.mp le)
  obtain ⟨k,ku,kl,p,_,rfl,hp⟩ := (isPrimePow_nat_iff_bounded_log a).mp P
  have top : k ≤ L := ku.trans (Nat.log_mono_right H)
  have ne : k ≠ 1 := by intro e;rw [e,pow_one] at np;contradiction
  apply mem_union.mpr
  by_cases even : k%2=0
  · have eq : (p^(k/2))^2 = p^k := by rw [← pow_mul,show k/2*2=k by omega]
    have := hp.pos
    exact .inl (mem_image.mpr ⟨p^(k/2),mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),Nat.le_sqrt'.mpr (eq.le.trans H)⟩,eq⟩)
  have less : p < B := by
    by_contra! h
    have low : 2^(L+1) ≤ B^3 := by
      unfold B
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have bad : 2^(L+1) ≤ N := low.trans ((Nat.pow_le_pow_left h 3).trans
      ((Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ k)).trans H))
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).not_ge bad
  exact .inr (mem_image.mpr ⟨(k/2,p),
    mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_range.mpr less⟩,
    by change p^(2*(k/2)+1) = p^k;rw [show 2*(k/2)+1=k by omega]⟩)

end PowerPairs

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R2_H1_R2.H2 := PowerPairs.exceptional
