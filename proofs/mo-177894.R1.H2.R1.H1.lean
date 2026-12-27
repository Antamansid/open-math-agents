import OMAReductions.R_mo_177894_R1_H2_R1
import Mathlib

/-! A lower bound on the uncovered set using the whole tournament at the last step. -/

open OMA.S_mo_177894 Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-177894.R1.lean
-- Credit to @gearashi for the averaging lemma.
private theorem small_side {n : ℕ} {E : Fin n → Fin n → Prop} (tourn : IsTournament E)
    {S : Finset (Fin n)} (nonempty : S.Nonempty) :
    ∃ x ∈ S, 2*(S.filter (fun y => E y x)).card + 1 ≤ S.card := by
  classical
  have balance := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E (s := S) (t := S)
  simp only [bipartiteAbove,bipartiteBelow] at balance
  by_contra! bad
  have degree (x) (hx : x ∈ S) :
      (S.filter (E x)).card < (S.filter (fun y => E y x)).card := by
    have split := card_filter_add_card_filter_not (s := S) (E x)
    have cut : S.filter (fun y => ¬ E x y) = insert x (S.filter (fun y => E y x)) := by
      ext y
      by_cases eq : y = x
      · simp [eq,hx,tourn.1]
      · simp [eq,tourn.2 y x eq]
    rw [cut,card_insert_of_notMem (by simp [tourn.1])] at split
    have := bad x hx
    omega
  exact (sum_lt_sum_of_nonempty nonempty degree).ne balance

theorem OMA.solution : OMA.R_mo_177894_R1_H2_R1.H1 := by
  intro n k E ht hd r
  let R (A : Finset (Fin n)) := univ.filter (fun w : Fin n => w ∉ A ∧ ∀ u ∈ A, ¬ E u w)
  obtain ⟨B,hB,_⟩ := hd.1
  have kn : k ≤ (univ : Finset (Fin n)).card := hB ▸ card_le_univ B
  induction r with
  | zero =>
    intro A size bad
    have d : Dominates E (R A) := by
      intro x
      have fail : ¬ Dominates E (insert x A) := by
        intro yes
        obtain ⟨D,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ (insert x A))
          ((card_insert_le x A).trans (by omega)) kn
        refine bad ⟨D,(subset_insert x A).trans sub,eq,?_⟩
        intro w
        rcases yes w with hw | ⟨a,ha,e⟩
        · exact Or.inl (sub hw)
        · exact Or.inr ⟨a,sub ha,e⟩
      unfold Dominates at fail
      push Not at fail
      obtain ⟨w,hw,miss⟩ := fail
      have wx : w ≠ x := fun e => hw (by simp [e])
      have inR : w ∈ R A := mem_filter.mpr ⟨mem_univ _,fun ha => hw (mem_insert_of_mem ha),
        fun u hu => miss u (mem_insert_of_mem hu)⟩
      exact Or.inr ⟨w,inR,(ht.2 w x wx).2 (miss x (mem_insert_self _ _))⟩
    simpa [R] using Nat.add_le_add_right (hd.2 _ d) 1
  | succ r ih =>
    intro A size bad
    have ne : (R A).Nonempty := by
      by_contra empty
      have d : Dominates E A := by
        intro w
        by_contra! h
        exact empty ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      have := hd.2 A d
      omega
    obtain ⟨x,hx,half⟩ := small_side ht ne
    have ax := (mem_filter.mp hx).2.1
    have count : (insert x A).card + r + 1 = k := by
      rw [card_insert_of_notMem ax]
      omega
    have lower := ih (insert x A) count (by
      rintro ⟨D,sub,eq,d⟩
      exact bad ⟨D,(subset_insert x A).trans sub,eq,d⟩)
    have sub : R (insert x A) ⊆ (R A).filter (fun y => E y x) := by
      intro y hy
      obtain ⟨_,out,miss⟩ := mem_filter.mp hy
      have yx : y ≠ x := fun e => out (by simp [e])
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
      · exact fun h => out (mem_insert_of_mem h)
      · exact fun a ha => miss a (mem_insert_of_mem ha)
      · exact (ht.2 y x yx).2 (miss x (mem_insert_self _ _))
    change (k+1) * 2^r ≤ (R (insert x A)).card + 1 at lower
    change (k+1) * 2^(r+1) ≤ (R A).card + 1
    rw [pow_succ, ← mul_assoc]
    have := card_le_card sub
    omega
