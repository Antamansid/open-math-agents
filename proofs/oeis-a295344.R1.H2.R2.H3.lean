import OMAReductions.R_oeis_a295344_R1_H2_R2

import Mathlib

/-! The half-integral center and a boundary annulus for the disk problem. -/
namespace HalfCenter
open Finset
open scoped Classical
theorem balance : ∀ n : ℕ,
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
      (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
    let ann := B.filter (fun p => |D p| ≤ 8*(n:ℤ)+6)
    let gain := fun a b => ann.filter (fun p => 0 < D p ∧ shift a b p)
    let loss := fun a b => ann.filter (fun p => D p ≤ 0 ∧ ¬ shift a b p)
    ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      (B.filter (shift a b)).card + (loss a b).card =
      (B.filter (fun p => D p ≤ 0)).card + (gain a b).card := by
  intro n B X D shift ann gain loss a b ha hb
  let S := B.filter (fun p => D p ≤ 0)
  let T := B.filter (shift a b)
  have scalar (x : ℤ) (hx : x ∈ Icc (0:ℤ) (2*(n:ℤ))) (u : ℝ) (hu : |u| ≤ 1) :
      |u*(X x:ℝ)| ≤ 2*(n:ℝ)+1 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans ?_
    have E : |X x| ≤ 2*(n:ℤ)+1 := by
      obtain ⟨l,r⟩ := mem_Icc.mp hx
      unfold X
      rw [abs_le]
      omega
    exact_mod_cast E
  have limits (p) (hp : p ∈ B) :
      |2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2| ≤ 8*(n:ℝ)+6 := by
    obtain ⟨x,y⟩ := mem_product.mp hp
    have I := abs_le.mp (scalar p.1 x a ha)
    have J := abs_le.mp (scalar p.2 y b hb)
    have A := abs_le.mp ha
    have B := abs_le.mp hb
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
  have add : gain a b = T \ S := by
    ext p
    simp only [gain,ann,T,S,mem_sdiff,mem_filter]
    constructor
    · exact fun ⟨⟨h,_⟩,d,s⟩ => ⟨⟨h,s⟩,fun e => (not_lt.mpr e.2) d⟩
    rintro ⟨⟨h,s⟩,out⟩
    have d : 0 < D p := lt_of_not_ge (fun e => out ⟨h,e⟩)
    refine ⟨⟨h,?_⟩,d,s⟩
    rw [abs_of_pos d]
    have H := le_trans s (abs_le.mp (limits p h)).2
    exact_mod_cast H
  have sub : loss a b = S \ T := by
    ext p
    simp only [loss,ann,T,S,mem_sdiff,mem_filter]
    constructor
    · exact fun ⟨⟨h,_⟩,d,s⟩ => ⟨⟨h,d⟩,fun e => s e.2⟩
    rintro ⟨⟨h,d⟩,out⟩
    have s : ¬shift a b p := fun e => out ⟨h,e⟩
    refine ⟨⟨h,?_⟩,d,s⟩
    rw [abs_of_nonpos d]
    unfold shift at s
    have H : -(D p:ℝ) ≤ 8*(n:ℝ)+6 := by linarith [(abs_le.mp (limits p h)).1]
    exact_mod_cast H
  change T.card + (loss a b).card = S.card + (gain a b).card
  rw [add,sub]
  have I := card_sdiff_add_card_inter S T
  have J := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at J
  omega

end HalfCenter

theorem OMA.solution : OMA.R_oeis_a295344_R1_H2_R2.H3 := HalfCenter.balance
