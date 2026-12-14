import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1
import Mathlib
open Finset Matrix
namespace Punctured
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : ℕ}

def rows (M : Matrix I I ℝ) (k : ℕ) (x : I) : Prop :=
  (∀ i, ∃ v, 0 < M i v) ∧ ∀ s : Finset I,
    (∀ i ∈ s, ∀ j ∈ s, ∀ v, 0 < M i v → 0 < M j v → i = j) →
    s.card ≤ k ∧ (s.card = k → ∃ i ∈ s, 0 < M i x)

theorem weight (k : ℕ) (M : Matrix I I ℝ)
    (hk : 4 ≤ k) (hd : ∀ i, M i i = 0)
    (ho : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = (k:ℝ)-1)
    (hu : IsUnit M) (hn : ∀ i j, 0 ≤ M⁻¹ i j) :
    ∃ x, rows M k x := by
  let w := M⁻¹ *ᵥ (fun _ => (1:ℝ))
  have hw (i) : 0 ≤ w i := by
    change 0 ≤ ∑ j, M⁻¹ i j * 1
    exact sum_nonneg fun j _ => mul_nonneg (hn i j) (by norm_num)
  have he (i) : ∑ j, M i j * w j = 1 := by
    change (M *ᵥ w) i = 1
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hu),
      one_mulVec]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have ent (i v : I) : M i v = (if i = v then (1:ℝ) else 0) +
      (if 0 < M i v then (k:ℝ) else 0) - 1 := by
    by_cases h : i = v
    · subst v; simp [hd]
    · rcases ho i v h with h'|h'
      · norm_num [h,h']
      · simp [h,h',show (0:ℝ) < k-1 by linarith]
  obtain ⟨x,_,hx⟩ := exists_max_image univ w univ_nonempty
  refine ⟨x,?_,?_⟩
  · intro i
    by_contra! h
    have hh := sum_nonpos (s:=univ) (fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hw j))
    rw [he] at hh
    norm_num at hh
  intro s dis
  have hsum : ∑ v, ((∑ i ∈ s, M i v)*w v) = (s.card:ℝ) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [he]
    simp
  have bound (v : I) : ∑ i ∈ s, M i v = (if v ∈ s then (1:ℝ) else 0) +
      (k:ℝ)*((s.filter fun i => 0 < M i v).card : ℝ) - s.card := by
    conv_lhs => arg 2; ext i; rw [ent]
    have hsingle : (∑ i ∈ s, if i = v then (1:ℝ) else 0) = if v ∈ s then 1 else 0 := by simp
    rw [sum_sub_distrib,sum_add_distrib,hsingle,← sum_filter]
    simp [mul_comm]
  have hle (v : I) : (∑ i ∈ s, M i v) ≤ (if v ∈ s then (1:ℝ) else 0) + k - s.card := by
    have hf : (s.filter fun i => 0 < M i v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact dis i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 v
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hf' : ((s.filter fun i => 0 < M i v).card : ℝ) ≤ 1 := by exact_mod_cast hf
    rw [bound]
    nlinarith
  constructor
  · by_contra! hc
    have hsc : (k:ℝ)+1 ≤ s.card := by exact_mod_cast hc
    have hzero : (s.card:ℝ) ≤ 0 := by
      rw [← hsum]
      apply sum_nonpos
      intro v _
      apply mul_nonpos_of_nonpos_of_nonneg _ (hw v)
      have := hle v
      split_ifs at this <;> linarith
    linarith
  intro heq
  by_contra! hnone
  have empty : (s.filter fun i => 0 < M i x) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => not_lt.mpr (hnone i hi)
  have hcomp (v : I) : ((∑ i ∈ s, M i v)*w v) ≤
      (if v ∈ s then w v else 0) - (if v = x then (k:ℝ)*w x else 0) := by
    by_cases hv : v = x
    · subst v
      rw [bound,empty,card_empty,Nat.cast_zero,heq,if_pos rfl]
      split_ifs <;> linarith
    · rw [if_neg hv,sub_zero]
      have := hle v
      rw [heq] at this
      split_ifs at * <;> nlinarith [hw v]
  have ht := sum_le_sum (s:=univ) (fun v _ => hcomp v)
  rw [hsum,sum_sub_distrib,← sum_filter] at ht
  have hf : (univ.filter fun v => v ∈ s) = s := by ext; simp
  rw [hf,heq] at ht
  have hm : ∑ v ∈ s, w v ≤ ∑ _v ∈ s, w x := sum_le_sum fun v _ => hx v (mem_univ _)
  rw [sum_const,nsmul_eq_mul,heq] at hm
  simp at ht
  linarith

end Punctured

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1.H1 := fun _ _ _ _ k M => Punctured.weight k M
