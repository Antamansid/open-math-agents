import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R3
import Mathlib
open OMA.S_wpc_illumination_conjecture (CoveredBy)

namespace NetCover
open Finset

theorem poly (n m : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (hu : Set.range u ⊆ K) :
    ∀ x ∈ convexHull ℝ (Set.range u), ∃ i, ∃ y ∈ K,
      (1-1/((n:ℝ)+1)) • y + (1/((n:ℝ)+1)) • u i = x := by
  classical
  intro x hx
  obtain ⟨ι,fi,z,w,hs,hi,hpos,hw,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hc : Fintype.card ι ≤ n+1 := by
    refine hi.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
    exact (Submodule.finrank_le _).trans (by simp)
  let a := 1/((n:ℝ)+1)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hnemp : (univ : Finset ι).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hw
    norm_num at hw
  have ex : ∃ j, a ≤ w j := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty hnemp (fun j _ => h j)
    rw [hw,sum_const,card_univ,nsmul_eq_mul] at hh
    unfold a at hh
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)] at hh
    have : (Fintype.card ι : ℝ) ≤ n+1 := by exact_mod_cast hc
    linarith
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,hi'⟩ := hs (Set.mem_range_self j)
  let f (k : ι) := w k - if k = j then a else 0
  have hf (k : ι) : 0 ≤ f k := by
    unfold f
    split
    · subst k; exact sub_nonneg.mpr hj
    · simpa using (hpos k).le
  have hwf : ∑ k, f k = 1-a := by simp [f,sum_sub_distrib,hw]
  have hsum : ∑ k, f k/(1-a)=1 := by
    rw [← sum_div,hwf,div_self (by linarith)]
  have hy := hK.sum_mem (fun k _ => div_nonneg (hf k) (sub_nonneg.mpr ha.le)) hsum
    (z := z) (fun k _ => hu (hs (Set.mem_range_self k)))
  refine ⟨i,_,hy,?_⟩
  change (1-a) • (∑ k, (f k/(1-a)) • z k) + a • u i = x
  have hmul (k : ι) : (1-a) • ((f k/(1-a)) • z k) = f k • z k := by
    rw [smul_smul,mul_div_cancel₀ _ (by linarith)]
  rw [smul_sum,hi']
  simp_rw [hmul]
  have hsub : (∑ k, f k • z k) = (∑ k, w k • z k) - a • z j := by
    simp [f,sub_smul,sum_sub_distrib,ite_smul]
  rw [hsub,he,sub_add_cancel]

end NetCover

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1_H2_R3.H3 := NetCover.poly

