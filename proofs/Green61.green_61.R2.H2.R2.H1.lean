import OMAReductions.R_Green61_green_61_R2_H2_R2
import Mathlib

/-! Localized square incidences and deletion-resistant subfamilies. -/

namespace SquareCore
open Finset
open scoped Pointwise

theorem wedges (S A Y : Finset ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ∈ S, f i ∈ A) (hg : ∀ i ∈ S, g i ∈ Y)
    (he : ∀ i ∈ S, f i + g i = i^2) :
    S.card ^ 2 ≤ A.card * (S.card + 2 * ∑ d ∈ Y - Y, d.divisors.card) := by
  let T := (S ×ˢ S).filter (fun w => f w.1 = f w.2)
  let W := T.filter (fun w => w.2 < w.1)
  have lower : S.card^2 ≤ A.card*T.card := by
    let B (a : ℕ) := S.filter (fun i => f i = a)
    have h₁ : S.card = ∑ a ∈ A, (B a).card := card_eq_sum_card_fiberwise (f:=f) hf
    have h₂ : T.card = ∑ a ∈ A, (B a).card^2 := by
      have hm : Set.MapsTo (fun w : ℕ × ℕ => f w.1) T A := by
        intro w hw
        exact hf _ (mem_product.mp (mem_filter.mp hw).1).1
      rw [card_eq_sum_card_fiberwise hm]
      apply sum_congr rfl
      intro a _
      have eq : T.filter (fun w => f w.1 = a) = B a ×ˢ B a := by
        ext w
        simp only [B,T,mem_filter,mem_product]
        grind
      rw [eq,card_product,sq]
    rw [h₁,h₂]
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => 1) (fun a => (B a).card)
  have info {i j : ℕ} (h : (i,j) ∈ W) :
      j < i ∧ g i - g j ∈ Y - Y ∧ g i - g j = (i-j)*(i+j) := by
    obtain ⟨h,hji⟩ := mem_filter.mp h
    obtain ⟨hm,hf⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    change j < i at hji
    change f i = f j at hf
    refine ⟨hji,mem_sub.mpr ⟨_,hg i hi,_,hg j hj,rfl⟩,?_⟩
    have h₁ := he i hi
    have h₂ := he j hj
    have hh : (i-j)*(i+j) + j^2 = i^2 := by
      have hk := congrArg (fun x => x*(i+j)) (Nat.sub_add_cancel hji.le)
      change (i-j+j)*(i+j) = i*(i+j) at hk
      nlinarith
    omega
  have hw : W.card ≤ ∑ d ∈ Y - Y, d.divisors.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun w => ⟨g w.1 - g w.2,w.1-w.2⟩)
    · rintro ⟨i,j⟩ h
      obtain ⟨lt,mem,eq⟩ := info h
      exact mem_sigma.mpr ⟨mem,Nat.mem_divisors.mpr
        ⟨⟨_,eq⟩,by change g i-g j ≠ 0; rw [eq]; exact mul_ne_zero (by omega) (by omega)⟩⟩
    · rintro ⟨i,j⟩ hh ⟨k,l⟩ hk eq
      obtain ⟨lt,_,e⟩ := info hh
      obtain ⟨lt',_,e'⟩ := info hk
      have e₁ : g i - g j = g k - g l := congrArg Sigma.fst eq
      have e₂ : i-j = k-l := congrArg (fun w : Σ _ : ℕ, ℕ => w.2) eq
      rw [e,e',← e₂] at e₁
      have := Nat.mul_left_cancel (by omega : 0 < i-j) e₁
      exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  have sub : T ⊆ S.diag ∪ W ∪ W.image Prod.swap := by
    rintro ⟨i,j⟩ h
    obtain ⟨hm,hf⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    rcases lt_trichotomy j i with lt|rfl|lt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,lt⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hi,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,hf.symm⟩,lt⟩,rfl⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_union_le S.diag W
  have w : (W.image Prod.swap).card ≤ W.card := card_image_le
  have vd : S.diag.card = S.card := by simp
  exact lower.trans (Nat.mul_le_mul_left _ (by omega))

def roots (n : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun i => i^2 ∈ A+B)

theorem local_bound (n : ℕ) (A B : Finset ℕ) :
    (roots n A B).card^2 ≤ A.card *
      ((roots n A B).card + 2 * ∑ d ∈ B-B, d.divisors.card) := by
  classical
  have rep (i : ℕ) (hi : i ∈ roots n A B) : ∃ a b, a ∈ A ∧ b ∈ B ∧ a+b = i^2 := by
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (mem_filter.mp hi).2
    exact ⟨a,b,ha,hb,e⟩
  choose! f g h using rep
  exact wedges (roots n A B) A B f g (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2)

theorem prune (n : ℕ) (A : Finset ℕ) (hn : 0 < n)
    (h : (Icc 1 n).image (· ^ 2) ⊆ A + A) :
    ∃ B ⊆ A, n ≤ 2*(roots n A B).card ∧
      ∀ Y ⊆ B, n*Y.card + 2*A.card*(roots n A (B \ Y)).card ≤ 2*A.card*(roots n A B).card := by
  have ha : 0 < A.card := by
    obtain ⟨a,ha,_⟩ := mem_add.mp (h (mem_image_of_mem (· ^ 2)
      (mem_Icc.mpr ⟨le_rfl, hn⟩)))
    exact card_pos.mpr ⟨a,ha⟩
  let score (B : Finset ℕ) := 2*A.card*(roots n A B).card + n*(A.card-B.card)
  obtain ⟨B,hB,top⟩ := exists_max_image A.powerset score (powerset_nonempty _)
  have sub := mem_powerset.mp hB
  have le := card_le_card sub
  have eq : roots n A A = Icc 1 n := filter_true_of_mem (fun i hi => h (mem_image_of_mem _ hi))
  refine ⟨B,sub,?_,?_⟩
  · have hs := top A (mem_powerset.mpr (Subset.refl _))
    unfold score at hs
    rw [eq,Nat.card_Icc] at hs
    have hm := Nat.mul_le_mul_left n (Nat.sub_le A.card B.card)
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [show A.card*(2*(roots n A B).card) = 2*A.card*(roots n A B).card by ring]
    rw [show n+1-1 = n by omega] at hs
    nlinarith
  · intro Y hy
    have hle := card_le_card hy
    have hs := top (B \ Y) (mem_powerset.mpr (sdiff_subset.trans sub))
    unfold score at hs
    rw [card_sdiff_of_subset hy,show A.card-(B.card-Y.card) = A.card-B.card+Y.card by omega,
      Nat.mul_add] at hs
    omega

theorem expansion (n : ℕ) (A B : Finset ℕ)
    (loss : ∀ Y ⊆ B, n*Y.card + 2*A.card*(roots n A (B \ Y)).card ≤ 2*A.card*(roots n A B).card)
    (Y : Finset ℕ) (hy : Y ⊆ B) (big : 4*A.card^2 ≤ n*Y.card) :
    (n*Y.card)^2 ≤ 16*A.card^3 * ∑ d ∈ Y-Y, d.divisors.card := by
  let m := A.card
  let r := (roots n A Y).card
  let D := ∑ d ∈ Y-Y, d.divisors.card
  have sub : roots n A B ⊆ roots n A (B \ Y) ∪ roots n A Y := by
    intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp hh
    by_cases h : b ∈ Y
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,mem_add.mpr ⟨a,ha,b,h,e⟩⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨hl,mem_add.mpr ⟨a,ha,b,mem_sdiff.mpr ⟨hb,h⟩,e⟩⟩)
  have hlo : n*Y.card ≤ 2*m*r := by
    have hc := Nat.mul_le_mul_left (2*A.card) ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.mul_add] at hc
    unfold r m
    have := loss Y hy
    omega
  by_cases h : m = 0
  · rw [h] at hlo
    rw [show n*Y.card = 0 by simpa using hlo]
    simp
  have hmr : 2*m ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by omega)
    rw [show 2*m*(2*m) = 4*A.card^2 by unfold m; ring]
    exact big.trans hlo
  have hb : r^2 ≤ m*(r+2*D) := local_bound n A Y
  have he : r^2 ≤ 4*m*D := by nlinarith [Nat.mul_le_mul_right r hmr]
  calc
    _ ≤ (2*m*r)^2 := Nat.pow_le_pow_left hlo _
    _ = (2*m)^2*r^2 := mul_pow ..
    _ ≤ (2*m)^2*(4*m*D) := Nat.mul_le_mul_left _ he
    _ = _ := by unfold D m; ring

end SquareCore

theorem OMA.solution : OMA.R_Green61_green_61_R2_H2_R2.H1 := by
  intro n A hn h
  obtain ⟨B,hB,half,loss⟩ := SquareCore.prune n A hn h
  exact ⟨B,hB,half,loss,SquareCore.expansion n A B loss⟩
