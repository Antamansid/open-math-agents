import OMAReductions.R_wp_sphere_packing_R3
import Mathlib

/-! Size and deletion constraints for the excluded-volume problem in dimension five.

H1 is the additive Brunn-Minkowski inequality for compact sets.
H2 supplies a compact increment inside the remaining radius.
H3 asks for the classical Rogers bound with rational slack.
The excluded volume of every packing of at most ten million
centers follows. The remaining case is a large connected cluster where every
proper nonempty deletion releases less than its share of volume. -/

namespace OMA.R_wp_sphere_packing_R3_H2_R2
open OMA.S_wp_sphere_packing OMA.R_wp_sphere_packing_R3 MeasureTheory
open scoped ENNReal Pointwise

def H1 : Prop := ∀ A B : Set (EuclideanSpace ℝ (Fin 5)),
    IsCompact A → IsCompact B → ∀ a b : ℝ, 0 < a → 0 < b →
    ENNReal.ofReal (a^5) ≤ volume A → ENNReal.ofReal (b^5) ≤ volume B →
    ENNReal.ofReal ((a+b)^5) ≤ volume (A+B)

def H2 : Prop := ∃ B : Set (EuclideanSpace ℝ (Fin 5)), IsCompact B ∧
    ENNReal.ofReal ((0.988 : ℝ)^5) ≤ volume B ∧
    ∀ x : EuclideanSpace ℝ (Fin 5),
      Metric.closedBall x 1.291 + B ⊆ Metric.ball x 2

def H3 : Prop := ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
    IsSpherePacking 5 (↑F : Set _) →
    ENNReal.ofReal ((1.58529 : ℝ)^5 * F.card) ≤
      volume (⋃ x ∈ F, Metric.closedBall x 1.291)

def H4 : Prop := ∀ F : Finset (EuclideanSpace ℝ (Fin 5)),
    IsSpherePacking 5 (↑F : Set _) → 10000000 < F.card →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A ⊂ F → A.Nonempty →
      ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4) →
    (∀ G : Finset (EuclideanSpace ℝ (Fin 5)), G ⊂ F → G.Nonempty →
      (volume (⋃ x ∈ F, Metric.ball x 2)).toReal <
      (volume (⋃ x ∈ G, Metric.ball x 2)).toReal +
        ((F.card : ℝ) - G.card) * (8 * Real.sqrt 2)) →
    (F.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal

lemma small (bm : H1) (inc : H2) (rogers : H3)
    (F : Finset (EuclideanSpace ℝ (Fin 5))) (hp : IsSpherePacking 5 (↑F : Set _))
    (hF : F.Nonempty) (hf : F.card ≤ 10000000) :
    (F.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal := by
  let t := (F.card : ℝ) ^ ((5 : ℝ)⁻¹)
  have hc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have he : t^5 = F.card := Real.rpow_inv_natCast_pow hc.le (by decide : (5:ℕ) ≠ 0)
  have hu : t ≤ 25.12 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 25.12)
    rw [he]
    exact (show (F.card : ℝ) ≤ 10000000 by exact_mod_cast hf).trans (by norm_num)
  let A := ⋃ x ∈ F, Metric.closedBall x (1.291 : ℝ)
  have hA : IsCompact A := F.finite_toSet.isCompact_biUnion (fun x _ => isCompact_closedBall _ _)
  obtain ⟨B,hB,hvol,hsub⟩ := inc
  have hh : A+B ⊆ ⋃ x ∈ F, Metric.ball x 2 := by
    rintro _ ⟨u,hu',v,hv,rfl⟩
    obtain ⟨x,hx,hux⟩ := Set.mem_iUnion₂.mp hu'
    exact Set.mem_iUnion₂.mpr ⟨x,hx,hsub x (Set.add_mem_add hux hv)⟩
  have hb := bm A B hA hB (1.58529*t) 0.988 (by positivity) (by norm_num)
    (by rw [mul_pow,he];exact rogers F hp) hvol
  have hfinal := ENNReal.toReal_mono (excluded_finite F) (hb.trans (measure_mono hh))
  rw [ENNReal.toReal_ofReal (by positivity)] at hfinal
  apply le_trans _ hfinal
  have hx : 8 * Real.sqrt 2 ≤ 1.62451^5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (F.card : ℝ)*1.62451^5 := mul_le_mul_of_nonneg_left hx hc.le
    _ = (1.62451*t)^5 := by rw [mul_pow,he,mul_comm]
    _ ≤ _ := by gcongr; linarith

-- The disconnected case follows the parent reduction's clusters lemma by @Ethant35.
lemma all_sets (bm : H1) (inc : H2) (rogers : H3) (big : H4)
    (F : Finset (EuclideanSpace ℝ (Fin 5))) (hp : IsSpherePacking 5 (↑F : Set _)) :
    (F.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume (⋃ x ∈ F, Metric.ball x 2)).toReal := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hsize : F.card ≤ 10000000
    · rcases F.eq_empty_or_nonempty with rfl | ne
      · simp
      exact small bm inc rogers F hp ne hsize
    have inner (A : Finset (EuclideanSpace ℝ (Fin 5))) (ha : A ⊂ F) :
        (A.card : ℝ) * (8 * Real.sqrt 2) ≤ (volume (⋃ x ∈ A, Metric.ball x 2)).toReal :=
      ih A ha (fun x hx y hy => hp x (ha.1 hx) y (ha.1 hy))
    by_cases conn : ∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A ⊂ F → A.Nonempty →
        ∃ x ∈ A, ∃ y ∈ F, y ∉ A ∧ dist x y < 4
    · by_contra! h
      refine (not_le_of_gt h) (big F hp (by omega) conn ?_)
      intro G hg _
      linarith [inner G hg]
    push Not at conn
    obtain ⟨A, ha, hne, hfar⟩ := conn
    have hd : Disjoint (⋃ y ∈ F \ A, Metric.ball y 2) (⋃ x ∈ A, Metric.ball x 2) := by
      apply Set.disjoint_left.mpr
      intro z hy hx
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_sdiff, Metric.mem_ball] at hy hx
      obtain ⟨y, ⟨hy, hya⟩, hzy⟩ := hy
      obtain ⟨x, hx, hzx⟩ := hx
      rw [dist_comm z x] at hzx
      linarith [hfar x hx y hy hya, dist_triangle x z y]
    have heq : (⋃ y ∈ F \ A, Metric.ball y 2) ∪ (⋃ x ∈ A, Metric.ball x 2) =
        ⋃ x ∈ F, Metric.ball x 2 := by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, exists_prop]
      constructor
      · rintro (⟨y, ⟨hy, _⟩, hzy⟩ | ⟨y, hy, hzy⟩)
        · exact ⟨y, hy, hzy⟩
        · exact ⟨y, ha.1 hy, hzy⟩
      · rintro ⟨y, hy, hzy⟩
        by_cases hya : y ∈ A
        · exact Or.inr ⟨y, hya, hzy⟩
        · exact Or.inl ⟨y, ⟨hy, hya⟩, hzy⟩
    rw [← heq, ← Finset.card_sdiff_add_card_eq_card ha.1, Nat.cast_add, add_mul]
    have hm : MeasurableSet (⋃ x ∈ A, Metric.ball x 2) :=
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet
    rw [measure_union hd hm, ENNReal.toReal_add (excluded_finite _) (excluded_finite _)]
    exact add_le_add (inner _ (Finset.sdiff_ssubset ha.1 hne)) (inner A ha)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_sphere_packing_R3.H2 := by
  intro bm inc rogers big F hp _ _
  exact all_sets bm inc rogers big F hp

end OMA.R_wp_sphere_packing_R3_H2_R2
