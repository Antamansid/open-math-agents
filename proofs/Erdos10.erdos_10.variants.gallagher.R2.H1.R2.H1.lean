import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2

import Mathlib

/-! Prime-pair correlations and the discrete Fourier energy of shifted weights. -/
namespace ShiftSpectrum
open Finset
open scoped Classical ComplexConjugate
theorem padded : ∀ (v : ℕ → ℝ), (∀ j, 0 ≤ v j) →
    ∀ (Q : Finset (Multiset ℕ)) (s : Multiset ℕ → ℕ) (N H : ℕ),
      (∀ t ∈ Q, s t ≤ H) →
      (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j*v (j+Nat.dist (s t) (s u))) ≤
      ∑ t ∈ Q, ∑ u ∈ Q, ∑ a ∈ range (N+H), ∑ b ∈ range (N+H),
        if a+s t = b+s u then v a*v b else 0 := by
  intro v hv Q s N H small
  apply sum_le_sum
  intro t ht
  let F := fun (u : Multiset ℕ) (a b : ℕ) =>
    if a+s t = b+s u then v a*v b else 0
  have pos (u a b) : 0 ≤ F u a b := by
    unfold F
    split
    · exact mul_nonneg (hv _) (hv _)
    · exact le_rfl
  change _ ≤ ∑ u ∈ Q, ∑ a ∈ range (N+H), ∑ b ∈ range (N+H), F u a b
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset t Q)
    (fun u _ _ => sum_nonneg fun a _ => sum_nonneg fun b _ => pos u a b))
  apply sum_le_sum
  intro u hu
  have U := small u (mem_of_mem_erase hu)
  have T := small t ht
  let f := fun j => j + (s u - s t)
  let g := fun j => j + (s t - s u)
  have sub : (range N).image f ⊆ range (N+H) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have := mem_range.mp hj
    unfold f
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => sum_nonneg fun b _ => pos u a b))
  rw [sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq)]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  have G : g j ∈ range (N+H) := by unfold g;exact mem_range.mpr (by omega)
  refine le_trans ?_ (single_le_sum (f := F u (f j)) (fun b _ => pos u _ b) G)
  unfold F f g
  rw [if_pos (by omega : j+(s u-s t)+s t = j+(s t-s u)+s u)]
  rcases le_total (s t) (s u) with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.sub_eq_zero_of_le h,Nat.add_zero,mul_comm]
  rw [Nat.dist_eq_sub_of_le_right h,Nat.sub_eq_zero_of_le h,Nat.add_zero]

end ShiftSpectrum

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2.H1 := ShiftSpectrum.padded
