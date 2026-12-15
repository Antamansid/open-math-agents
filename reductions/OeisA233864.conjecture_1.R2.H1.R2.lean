import OMAReductions.R_OeisA233864_conjecture_1_R2
import Mathlib

/-!
Prime-power convolution with an explicit allowance for the diagonal,
squares and odd higher powers. In the finite prefix the distance d
can even be required to have prime predecessor and d ≤ 4464.
-/
namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R2
open Finset

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 522056 →
    ∃ d : ℕ, 2 ≤ d ∧ d < 2*n-1 ∧ d ≤ 4464 ∧ (d-1).Prime ∧
      (2*n-1-d).Prime ∧ (2*n-1+d).Prime

def H2 : Prop := ∀ N : ℕ, 1 ≤ N →
    ((range (N+1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card ≤
      N.sqrt + Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)

/-- Remaining prime-power convolution lower bound. -/
def H3 : Prop := ∀ n : ℕ, 522056 < n →
    let N := 2*(2*n-1)
    1+2*(N.sqrt + Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)) <
      ((range (N+1)).filter (fun a => IsPrimePow a ∧ IsPrimePow (N-a))).card

theorem main : H1 → H2 → H3 → OMA.R_OeisA233864_conjecture_1_R2.H1 := by
  intro small cost many n hn
  by_cases cut : n ≤ 522056
  · obtain ⟨d,a,b,_,_,p,q⟩ := small n hn cut
    exact ⟨d,mem_filter.mpr ⟨mem_Ico.mpr ⟨a,b⟩,p,q⟩⟩
  let c := 2*n-1
  let N := 2*c
  let A := (range (N+1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)
  let T := (range (N+1)).filter (fun a => IsPrimePow a ∧ IsPrimePow (N-a))
  let D := A.image (fun a => N-a)
  have size : 1+2*(N.sqrt + Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1)) < T.card := many n (by omega)
  have C : A.card ≤ N.sqrt + Nat.log 2 N / 2 * 2^(Nat.log 2 N / 3 + 1) := cost N (by unfold N c;omega)
  have U : (insert c (A ∪ D)).card ≤ 1+2*A.card := by
    have := card_insert_le c (A ∪ D)
    have := card_union_le A D
    have : D.card ≤ A.card := card_image_le
    omega
  obtain ⟨a,ma,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert c (A ∪ D)).card < T.card by omega)
  obtain ⟨r,hp,hq⟩ := mem_filter.mp ma
  have bound := mem_range.mp r
  have p : a.Prime := by
    by_contra np
    exact out (mem_insert_of_mem (mem_union.mpr (.inl (mem_filter.mpr ⟨r,hp,np⟩))))
  have q : (N-a).Prime := by
    by_contra nq
    exact out (mem_insert_of_mem (mem_union.mpr (.inr (mem_image.mpr
      ⟨N-a,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,nq⟩,by omega⟩))))
  have ne : a ≠ c := fun eq => out (mem_insert.mpr (.inl eq))
  have Nval : N = 2*c := rfl
  have odd : c%2 = 1 := by unfold c;omega
  have pa := p.eq_two_or_odd
  have qb := q.eq_two_or_odd
  have := p.two_le
  have := q.two_le
  change ((Ico 2 c).filter fun m => (c-m).Prime ∧ (c+m).Prime).Nonempty
  rcases lt_or_gt_of_ne ne with lo|hi
  · refine ⟨c-a,mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold c at *;omega,by omega⟩,?_,?_⟩⟩
    · rwa [show c-(c-a) = a by omega]
    rwa [show c+(c-a) = N-a by omega]
  refine ⟨a-c,mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold c at *;omega,by omega⟩,?_,?_⟩⟩
  · rwa [show c-(a-c) = N-a by omega]
  rwa [show c+(a-c) = a by omega]

end OMA.R_OeisA233864_conjecture_1_R2_H1_R2
