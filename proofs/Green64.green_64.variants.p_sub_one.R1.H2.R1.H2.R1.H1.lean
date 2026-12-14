import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H2_R1_H2_R1
import Mathlib

/-! A finite square-divisor transfer from Möbius to Liouville sums. -/

namespace SquareTransfer
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius

theorem unique {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (sa : Squarefree a) (sb : Squarefree b) (h : d^2*a = e^2*b) : d = e := by
  apply Nat.factorization_inj hd.ne' he.ne'
  ext p
  have H := congrArg Nat.factorization h
  rw [Nat.factorization_mul (by positivity) ha.ne',Nat.factorization_mul (by positivity) hb.ne',
    Nat.factorization_pow,Nat.factorization_pow] at H
  have H' := DFunLike.congr_fun H p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at H'
  have := (Nat.squarefree_iff_factorization_le_one ha.ne').mp sa p
  have hh := (Nat.squarefree_iff_factorization_le_one hb.ne').mp sb p
  omega

def part (A : Finset ℕ) (d : ℕ) : ℤ :=
  ∑ p ∈ A.filter (fun p => d^2 ∣ p-1), μ ((p-1)/d^2)

theorem identity (A : Finset ℕ) (N : ℕ) (hA : A ⊆ Icc 2 N) :
    (∑ i ∈ range N, part A (i+1)) = ∑ p ∈ A, (-1:ℤ)^Ω (p-1) := by
  simp only [part,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hp)
  have hn : 0 < p-1 := by omega
  obtain ⟨a,d,ha,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hdN : d-1 < N := by
    have := Nat.le_of_dvd hn (show d^2 ∣ p-1 from ⟨a,he.symm⟩)
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.sub_add_cancel hd]
  rw [sum_eq_single_of_mem (d-1) (mem_range.mpr hdN)]
  · rw [Nat.sub_add_cancel hd,if_pos (show d^2 ∣ p-1 from ⟨a,he.symm⟩),
      ← he,Nat.mul_div_cancel_left _ (by positivity : 0 < d^2),moebius_apply_of_squarefree hs,
      cardFactors_mul (by positivity) ha.ne',cardFactors_pow,pow_add,pow_mul]
    norm_num
  · intro j _ hj
    split
    · rename_i hdiv
      apply moebius_eq_zero_of_not_squarefree
      intro hsq
      have hh := Nat.mul_div_cancel' hdiv
      have hj' := unique ha (Nat.div_pos (Nat.le_of_dvd hn hdiv) (by positivity))
        hd (Nat.succ_pos j) hs hsq (he.trans hh.symm)
      omega
    · rfl

theorem part_bound (A : Finset ℕ) (M d : ℕ) (hA : A ⊆ Icc 2 M) :
    (d:ℤ)^2 * part A d ≤ (M:ℤ) := by
  let S := A.filter (fun p => d^2 ∣ p-1)
  have hc : S.card ≤ M/d^2 := by
    have h : (Icc 1 (M/d^2)).card = M/d^2 := by simp
    rw [← h]
    apply card_le_card_of_injOn (fun p => (p-1)/d^2)
    · intro p hp
      obtain ⟨hm,hd⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hm)
      have hn : 0 < p-1 := by omega
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn),
        Nat.div_le_div_right (by omega)⟩
    · intro p hp q hq he
      have := congrArg (· * d^2) he
      dsimp only at this
      rw [Nat.div_mul_cancel (mem_filter.mp hp).2,Nat.div_mul_cancel (mem_filter.mp hq).2] at this
      have := (mem_Icc.mp (hA (mem_filter.mp hp).1)).1
      have := (mem_Icc.mp (hA (mem_filter.mp hq).1)).1
      omega
  have hs : part A d ≤ (S.card:ℤ) := by
    unfold part
    rw [← Nat.smul_one_eq_cast,← sum_const]
    apply sum_le_sum
    intro p _
    by_cases h : Squarefree ((p-1)/d^2)
    · rw [moebius_apply_of_squarefree h]
      rcases neg_one_pow_eq_or ℤ (Ω ((p-1)/d^2)) with he|he <;> omega
    · rw [moebius_eq_zero_of_not_squarefree h]
      decide
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  exact_mod_cast (Nat.mul_le_mul_left (d^2) hc).trans (Nat.mul_div_le M (d^2))

theorem small (A : Finset ℕ) (D B : ℕ)
    (h : ∀ d ∈ Icc 1 D, (16:ℤ)*d^2 * part A d ≤ B) :
    8*(∑ i ∈ range D, part A (i+1)) ≤ (B:ℤ) := by
  let f (i : ℕ) : ℚ := -(B:ℚ)/(i+1)
  have he : (∑ i ∈ range D, 8*(part A (i+1):ℚ)) ≤ (B:ℚ) := by
    calc
      _ ≤ ∑ i ∈ range D, (f (i+1)-f i) := by
        apply sum_le_sum
        intro i hi
        have h₁ : (16:ℚ)*((i:ℚ)+1)^2 * part A (i+1) ≤ B := by
          exact_mod_cast h (i+1) (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩)
        apply le_trans (b := (B:ℚ)/(2*((i:ℚ)+1)^2))
        · rw [le_div_iff₀ (by positivity)]
          linarith
        · simp only [f,Nat.cast_succ]
          field_simp
          nlinarith [Nat.cast_nonneg (α := ℚ) B,
            mul_nonneg (Nat.cast_nonneg (α := ℚ) B) (Nat.cast_nonneg (α := ℚ) i)]
      _ ≤ _ := by
        rw [sum_range_sub]
        simp only [f,Nat.cast_zero,zero_add,div_one,sub_neg_eq_add,neg_div]
        exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  rw [← mul_sum] at he
  exact_mod_cast he

theorem large (A : Finset ℕ) (M D N : ℕ) (hd : 0 < D) (hn : D ≤ N)
    (hA : A ⊆ Icc 2 M) :
    (D:ℤ)*(∑ i ∈ Ico D N, part A (i+1)) ≤ M := by
  let f (i : ℕ) : ℚ := -(M:ℚ)/i
  have he : (∑ i ∈ Ico D N, (part A (i+1):ℚ)) ≤ (M:ℚ)/D := by
    calc
      _ ≤ ∑ i ∈ Ico D N, (f (i+1)-f i) := by
        apply sum_le_sum
        intro i hi
        have hpos : (0:ℚ) < i := by exact_mod_cast hd.trans_le (mem_Ico.mp hi).1
        have h₁ : ((i:ℚ)+1)^2 * part A (i+1) ≤ M := by
          exact_mod_cast part_bound A M (i+1) hA
        apply le_trans (b := (M:ℚ)/((i:ℚ)+1)^2)
        · rw [le_div_iff₀ (by positivity),mul_comm]
          exact h₁
        · simp only [f,Nat.cast_succ]
          field_simp
          nlinarith [Nat.cast_nonneg (α := ℚ) M]
      _ ≤ _ := by
        rw [sum_Ico_sub f hn]
        simp only [f,neg_div,sub_neg_eq_add]
        exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  rw [le_div_iff₀ (by positivity),mul_comm] at he
  exact_mod_cast he

theorem transfer (M D B : ℕ) (A : Finset ℕ) (hd : 0 < D) (hA : A ⊆ Icc 2 M)
    (h : ∀ d ∈ Icc 1 D, (16:ℤ)*d^2 * part A d ≤ B) :
    (D:ℤ)*(8*(∑ p ∈ A, (-1:ℤ)^Ω (p-1)) - B) ≤ 8*(M:ℤ) := by
  let N := max M D
  have hn : D ≤ N := le_max_right _ _
  have sub : A ⊆ Icc 2 N := hA.trans (Icc_subset_Icc_right (le_max_left ..))
  rw [← identity A N sub,← sum_range_add_sum_Ico (fun i => part A (i+1)) hn]
  linarith [large A M D N hd hn hA,
    mul_le_mul_of_nonneg_left (small A D B h) (Nat.cast_nonneg (α := ℤ) D)]

end SquareTransfer

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1_H2_R1.H1 := SquareTransfer.transfer
