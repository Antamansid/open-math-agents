import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1

import Mathlib

/-! Small-square and large-square estimates for intervals of length 16L.
We count positions, so multiple prime factors at a single position cause no overcount. -/
open scoped Classical
open Finset
namespace ShortSquares
theorem oneModulus (x N d : ℕ) (hd : 0 < d) :
    ((Ioc x (x+N)).filter (fun y => d ∣ y)).card ≤ N/d+1 := by
  let J := Ioc (x/d) (x/d+(N/d+1))
  have card : J.card = N/d+1 := by simp [J]
  rw [← card]
  apply card_le_card_of_injOn (fun y => y/d)
  · intro y hy
    obtain ⟨h,div⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := mem_Ioc.mp h
    apply mem_Ioc.mpr
    change x/d < y/d ∧ y/d ≤ x/d+(N/d+1)
    refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel div]),?_⟩
    have X := (Nat.div_lt_iff_lt_mul hd).mp (show x/d < x/d+1 by omega)
    have Y := (Nat.div_lt_iff_lt_mul hd).mp (show N/d < N/d+1 by omega)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd]
    simp only [Nat.succ_eq_add_one,add_mul,one_mul] at X Y ⊢
    omega
  intro a ha b hb eq
  have E := congrArg (fun t : ℕ => t*d) eq
  change a/d*d = b/d*d at E
  rwa [Nat.div_mul_cancel (mem_filter.mp ha).2,Nat.div_mul_cancel (mem_filter.mp hb).2] at E

theorem telescope (L k : ℕ) (hk : 0 < k) :
    16*L/((2*k+1)*(2*k+1)) + 4*L/(k+1) ≤ 4*L/k := by
  let a := 16*L/((2*k+1)*(2*k+1))
  let b := 4*L/(k+1)
  have A : a*((2*k+1)*(2*k+1)) ≤ 16*L := Nat.div_mul_le_self _ _
  have B : b*(k+1) ≤ 4*L := Nat.div_mul_le_self _ _
  change a+b ≤ 4*L/k
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  nlinarith [Nat.mul_le_mul_right k B]

theorem series (L n : ℕ) :
    (∑ i ∈ range n, (16*L/((2*(i+1)+1)*(2*(i+1)+1))+1)) + 4*L/(n+1) ≤ 4*L+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := telescope L (n+1) (by omega)
    omega

theorem small : ∀ x L : ℕ, 1 ≤ L →
    ((Ioc x (x+16*L)).filter (fun y => ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧ p*p ∣ y)).card + 4 ≤ 9*L := by
  intro x L hl
  let I := Ioc x (x+16*L)
  let A := I.filter (fun y => ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧ p*p ∣ y)
  let B := I.filter (fun y => 4 ∣ y)
  let d := fun i : ℕ => 2*(i+1)+1
  let F := fun i : ℕ => I.filter (fun y => d i*d i ∣ y)
  have incl : A ⊆ B ∪ (range (L-1)).biUnion F := by
    intro y hy
    obtain ⟨mem,p,hp,hb,hdiv⟩ := mem_filter.mp hy
    apply mem_union.mpr
    rcases hp.eq_two_or_odd with rfl | odd
    · exact .inl (mem_filter.mpr ⟨mem,hdiv⟩)
    have := hp.two_le
    have eq : d (p/2-1) = p := by unfold d;omega
    exact .inr (mem_biUnion.mpr ⟨p/2-1,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem,by rwa [eq]⟩⟩)
  have cb : B.card ≤ 16*L/4+1 := oneModulus x _ 4 (by decide)
  have cf : ((range (L-1)).biUnion F).card ≤
      ∑ i ∈ range (L-1), (16*L/(d i*d i)+1) := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro i _
    exact oneModulus x _ _ (by unfold d;positivity)
  have H := series L (L-1)
  rw [Nat.sub_add_cancel hl, Nat.mul_div_cancel _ hl] at H
  have U := (card_le_card incl).trans (card_union_le _ _)
  change A.card + 4 ≤ 9*L
  unfold d at cf
  omega

end ShortSquares

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1.H1 := ShortSquares.small
