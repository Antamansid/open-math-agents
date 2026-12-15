import OMAReductions.R_oeis_a295344_R1_H2_R2

import Mathlib

/-! The half-integral center and a boundary annulus for the disk problem. -/
namespace HalfCenter
open Finset
open scoped Classical
theorem twice {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (r : α → α) (inv : Function.Involutive r) (maps : ∀ a ∈ S, r a ∈ S)
    (flip : ∀ a, P (r a) ↔ ¬ P a) : S.card = 2*(S.filter P).card := by
  have E : S.filter (fun a => ¬P a) = (S.filter P).image r := by
    ext x
    constructor
    · intro hx
      obtain ⟨mem,neg⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨r x,mem_filter.mpr ⟨maps x mem,(flip x).mpr neg⟩,inv x⟩
    intro hx
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,pos⟩ := mem_filter.mp ma
    exact mem_filter.mpr ⟨maps a mem,fun h => (flip a).mp h pos⟩
  have C := card_filter_add_card_filter_not (s := S) P
  rw [E,card_image_of_injective _ inv.injective] at C
  omega

theorem symmetry : ∀ n : ℕ, 0 < n →
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    4 ∣ (B.filter (fun p => D p ≤ 0)).card := by
  intro n hn B X D
  let S := B.filter (fun p => D p ≤ 0)
  let r := fun x : ℤ => 2*(n:ℤ)-1-x
  have inv (x : ℤ) : r (r x) = x := by unfold r;ring
  have neg (x) : X (r x) = -X x := by unfold r X;ring
  have bound (x : ℤ) (h : X x ^ 2 ≤ (2*(n:ℤ))^2) : r x ∈ Icc (0:ℤ) (2*(n:ℤ)) := by
    have H : -(2*(n:ℤ)) ≤ X x ∧ X x ≤ 2*(n:ℤ) := by
      constructor <;> by_contra! e <;> nlinarith
    unfold X at H
    rw [mem_Icc]
    unfold r
    omega
  let T := S.filter (fun p => p.1 < (n:ℤ))
  have L : S.card = 2*T.card := by
    refine twice S _ (fun p => (r p.1,p.2)) (fun p => Prod.ext (inv _) rfl) ?_ ?_
    · intro p hp
      obtain ⟨mem,h⟩ := mem_filter.mp hp
      unfold D at h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨bound _ (by nlinarith [sq_nonneg (X p.2)]),
        (mem_product.mp mem).2⟩,?_⟩
      simp only [D,neg,neg_sq]
      exact h
    intro a
    change r a.1 < (n:ℤ) ↔ ¬ a.1 < (n:ℤ)
    unfold r
    omega
  have R : T.card = 2*(T.filter (fun p => p.2 < (n:ℤ))).card := by
    refine twice T _ (fun p => (p.1,r p.2)) (fun p => Prod.ext rfl (inv _)) ?_ ?_
    · intro p hp
      obtain ⟨s,a⟩ := mem_filter.mp hp
      obtain ⟨mem,h⟩ := mem_filter.mp s
      unfold D at h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp mem).1,
        bound _ (by nlinarith [sq_nonneg (X p.1)])⟩,?_⟩,a⟩
      simp only [D,neg,neg_sq]
      exact h
    intro a
    change r a.2 < (n:ℤ) ↔ ¬ a.2 < (n:ℤ)
    unfold r
    omega
  change 4 ∣ S.card
  rw [L,R]
  omega

end HalfCenter

theorem OMA.solution : OMA.R_oeis_a295344_R1_H2_R2.H1 := HalfCenter.symmetry
