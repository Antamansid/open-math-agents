import OMAReductions.R_Brocard_brocard_conjecture_R2_H2_R2

import Mathlib

/-! How many empty short windows are forced by one failure between squares? -/
namespace EmptyWindows
open Finset
theorem lower : ∀ p q h : ℕ, 2*h ≤ p → p < 4*h → p+2 ≤ q →
    ((Ioo (p^2) (q^2)).filter Nat.Prime).card < 4 →
    4*h ≤ ((Ico (4*h^2) (16*h^2+7*h)).filter (fun x => ∀ r ∈ Ioc x (x+h), ¬r.Prime)).card := by
  intro p q h lo hi sep few
  let P := (Ioo (p^2) (q^2)).filter Nat.Prime
  let S := Ico (p^2) (p^2+7*h)
  let T := (P ×ˢ range h).image (fun u => u.1 - (u.2+1))
  have small : T.card ≤ 3*h := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right h (Nat.le_of_lt_succ few)
  have size : S.card = 7*h := by simp [S]
  have C : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter _ _
  have B : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
  refine le_trans (show 4*h ≤ (S \ T).card by omega) (card_le_card ?_)
  intro x hx
  obtain ⟨mem,out⟩ := mem_sdiff.mp hx
  obtain ⟨a,b⟩ := mem_Ico.mp mem
  apply mem_filter.mpr
  constructor
  · rw [mem_Ico]
    constructor
    · nlinarith [Nat.pow_le_pow_left lo 2]
    nlinarith [Nat.pow_le_pow_left hi.le 2]
  intro r hr R
  obtain ⟨l,u⟩ := mem_Ioc.mp hr
  have H : r ∈ P := mem_filter.mpr ⟨mem_Ioo.mpr
    ⟨by omega,by nlinarith [Nat.pow_le_pow_left sep 2]⟩,R⟩
  exact out (mem_image.mpr ⟨(r,r-x-1),mem_product.mpr ⟨H,mem_range.mpr (by omega)⟩,
    by change r-(r-x-1+1) = x;omega⟩)

end EmptyWindows

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R2_H2_R2.H2 := EmptyWindows.lower
