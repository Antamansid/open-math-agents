import FormalConjectures.OEIS.«227923»
import Mathlib
/-! For three of the four forms, squares are excluded modulo three.
Count higher odd powers by a box of bases and exponents. -/
namespace OMA.R_OeisA227923_conjecture_3_R3
open Finset
open scoped Classical
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 1000000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ x ≤ 11132 ∧
      (6*x-1).Prime ∧ (12*x-1).Prime ∧ (6*y+1).Prime ∧ (6*y+5).Prime

def H2 : Prop := ∀ N : ℕ, 1 ≤ N →
    ((range (N+1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime ∧ ¬ ∃ m : ℕ, m*m = a)).card ≤
      Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)

def H3 : Prop := ∀ n : ℕ, 1000000 < n →
    let N := 12*n
    Nat.sqrt (6*n+1) + 4*(Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)) <
      ((Ico 1 n).filter (fun x => IsPrimePow (6*x-1) ∧ IsPrimePow (12*x-1) ∧
        IsPrimePow (6*(n-x)+1) ∧ IsPrimePow (6*(n-x)+5))).card

theorem main : H1 → H2 → H3 → type_of% @OeisA227923.conjecture_3 := by
  intro small cost many n hn
  by_cases cut : n ≤ 1000000
  · obtain ⟨x,y,hx,hy,e,_,a,b,c,d⟩ := small n hn cut
    exact ⟨x,y,hx,hy,e,a,b,c,d⟩
  let N := 12*n
  let A := (range (N+1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime ∧ ¬ ∃ m : ℕ, m*m = a)
  let B := Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)
  have size : A.card ≤ B := cost _ (by unfold N;omega)
  let F := (Ico 1 n).filter (fun x => IsPrimePow (6*x-1) ∧ IsPrimePow (12*x-1) ∧
    IsPrimePow (6*(n-x)+1) ∧ IsPrimePow (6*(n-x)+5))
  let S := (Icc 1 (Nat.sqrt (6*n+1))).image (fun m : ℕ => n-(m^2-1)/6)
  let C := A.image (fun a => (a+1)/6)
  let D := A.image (fun a => (a+1)/12)
  let E := A.image (fun a => n-(a-1)/6)
  let G := A.image (fun a => n-(a-5)/6)
  have hS : S.card ≤ Nat.sqrt (6*n+1) := card_image_le.trans (by simp)
  have hC : C.card ≤ B := card_image_le.trans size
  have hD : D.card ≤ B := card_image_le.trans size
  have hE : E.card ≤ B := card_image_le.trans size
  have hG : G.card ≤ B := card_image_le.trans size
  have hF : Nat.sqrt (6*n+1) + 4*B < F.card := many _ (by omega)
  have hU : (S ∪ C ∪ D ∪ E ∪ G).card < F.card := by
    have := card_union_le S C
    have := card_union_le (S ∪ C) D
    have := card_union_le (S ∪ C ∪ D) E
    have := card_union_le (S ∪ C ∪ D ∪ E) G
    omega
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card hU
  simp only [mem_union,not_or] at out
  obtain ⟨hx,a,b,c,d⟩ := mem_filter.mp hx
  obtain ⟨xl,xu⟩ := mem_Ico.mp hx
  have exc (z : ℕ) (hz : z ≤ N) (res : z%3=2) (pow : IsPrimePow z) (np : ¬ z.Prime) :
      z ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),pow,np,?_⟩
    rintro ⟨m,rfl⟩
    rw [← sq, Nat.pow_mod] at res
    have := Nat.mod_lt m (by decide : 0 < 3)
    interval_cases m%3 <;> norm_num at res
  refine ⟨x,n-x,xl,by omega,by omega,?_,?_,?_,?_⟩
  · by_contra np
    exact out.1.1.1.2 (mem_image.mpr ⟨_,exc _ (by unfold N;omega) (by omega) a np,by omega⟩)
  · by_contra np
    exact out.1.1.2 (mem_image.mpr ⟨_,exc _ (by unfold N;omega) (by omega) b np,by omega⟩)
  · by_contra np
    by_cases sq : ∃ m : ℕ, m^2 = 6*(n-x)+1
    · obtain ⟨m,hm⟩ := sq
      have pos : 1 ≤ m := by by_contra! h;rw [show m=0 by omega] at hm;omega
      exact out.1.1.1.1 (mem_image.mpr ⟨m,mem_Icc.mpr
        ⟨pos,Nat.le_sqrt'.mpr (by omega)⟩,by omega⟩)
    have h : 6*(n-x)+1 ∈ A :=
      mem_filter.mpr ⟨mem_range.mpr (by unfold N;omega),c,np,by simpa only [pow_two] using sq⟩
    exact out.1.2 (mem_image.mpr ⟨_,h,by omega⟩)
  · by_contra np
    exact out.2 (mem_image.mpr ⟨_,exc _ (by unfold N;omega) (by omega) d np,by omega⟩)

end OMA.R_OeisA227923_conjecture_3_R3
