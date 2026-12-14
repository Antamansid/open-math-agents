import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1
import Mathlib

/-! Recover interval frequencies from centered hinge means at rational knots. -/

namespace HingeCriterion
open Filter Topology MeasureTheory Finset

noncomputable def mean (S : Finset ℕ) (u : ℕ → ℝ) (t : ℝ) :=
  (∑ p ∈ S, (max (t-u p) 0 - max (-u p) 0)) / (S.card:ℝ)

theorem real_knots (S : ℕ → Finset ℕ) (u : ℕ → ℝ) (G : ℝ → ℝ)
    (hG : Continuous G)
    (h : ∀ q : ℚ, Tendsto (fun n => mean (S n) u q) atTop (𝓝 (G q))) (x : ℝ) :
    Tendsto (fun n => mean (S n) u x) atTop (𝓝 (G x)) := by
  have hm (n : ℕ) : Monotone (mean (S n) u) := by
    intro a b hab
    exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
      sub_le_sub (max_le_max (by linarith : a-u p ≤ b-u p) le_rfl) le_rfl)
      (Nat.cast_nonneg _)
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x:=x))
      (G x-y) (by linarith)
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn (show x-δ < x by linarith)
    have hq' := hd (x := (q:ℝ)) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at hq'
    filter_upwards [(h q).eventually_const_lt (show y < G q by linarith)] with n hn
    exact hn.trans_le (hm n hqx.le)
  · intro y hy
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x:=x))
      (y-G x) (by linarith)
    obtain ⟨q,hxq,hq⟩ := exists_rat_btwn (show x < x+δ by linarith)
    have hq' := hd (x := (q:ℝ)) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at hq'
    filter_upwards [(h q).eventually_lt_const (show G q < y by linarith)] with n hn
    exact lt_of_le_of_lt (hm n hxq.le) hn

theorem sandwich (s : Finset ℕ) (u : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    (((s.filter (fun p => u p ≤ a)).card:ℝ) / s.card ≤ slope (mean s u) a b) ∧
    (slope (mean s u) a b ≤ ((s.filter (fun p => u p < b)).card:ℝ) / s.card) := by
  rw [slope_def_field]
  unfold mean
  rw [← sub_div,div_right_comm,← sum_sub_distrib,sum_div]
  rw [← sum_boole,← sum_boole]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro p _
    apply (le_div_iff₀ (by linarith : 0 < b-a)).mpr
    simp only [max_def]
    split_ifs <;> simp only [one_mul,zero_mul] <;> linarith
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro p _
    apply (div_le_iff₀ (by linarith : 0 < b-a)).mpr
    simp only [max_def]
    split_ifs <;> simp only [one_mul,zero_mul] <;> linarith

theorem distribution (S : ℕ → Finset ℕ) (u : ℕ → ℝ) (G : ℝ → ℝ)
    (h : ∀ t, Tendsto (fun n => mean (S n) u t) atTop (𝓝 (G t)))
    (x d : ℝ) (hd : HasDerivAt G d x) (v : ℕ → ℝ)
    (hv : ∀ n, ((((S n).filter (fun p => u p < x)).card:ℝ) / (S n).card ≤ v n) ∧
      (v n ≤ (((S n).filter (fun p => u p ≤ x)).card:ℝ) / (S n).card)) :
    Tendsto v atTop (𝓝 d) := by
  have hs (a b : ℝ) : Tendsto (fun n => slope (mean (S n) u) a b) atTop (𝓝 (slope G a b)) := by
    simp only [slope_def_field]
    exact ((h b).sub (h a)).div_const _
  have hx := hasDerivAt_iff_tendsto_slope.mp hd
  rw [tendsto_order]
  constructor
  · intro l hl
    have hh := (hx.mono_left (nhdsLT_le_nhdsNE x)).eventually_const_lt hl
    obtain ⟨a,hal,ha⟩ := (hh.and self_mem_nhdsWithin).exists
    rw [slope_comm] at hal
    filter_upwards [(hs a x).eventually_const_lt hal] with n hn
    exact hn.trans_le ((sandwich (S n) u ha).2.trans (hv n).1)
  · intro l hl
    have hh := (hx.mono_left (nhdsGT_le_nhdsNE x)).eventually_lt_const hl
    obtain ⟨b,hbl,hb⟩ := (hh.and self_mem_nhdsWithin).exists
    filter_upwards [(hs x b).eventually_lt_const hbl] with n hn
    exact lt_of_le_of_lt ((hv n).2.trans (sandwich (S n) u hb).1) hn

theorem intervals (S : ℕ → Finset ℕ) (u : ℕ → ℝ) (F : ℝ → ℝ)
    (hf : Continuous F)
    (h : ∀ q : ℚ, Tendsto (fun n => mean (S n) u q) atTop
      (𝓝 (∫ x in (0:ℝ)..(q:ℝ), F x))) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n =>
      (((S n).filter (fun p => a ≤ u p ∧ u p ≤ b)).card:ℝ) / (S n).card)
      atTop (𝓝 (F b - F a)) := by
  let G (t : ℝ) := ∫ x in (0:ℝ)..t, F x
  have hd (t : ℝ) : HasDerivAt G (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have dist := distribution S u G (real_knots S u G hg h)
  have incl (n : ℕ) (t : ℝ) : (((S n).filter (fun p => u p < t)).card:ℝ) / (S n).card ≤
      (((S n).filter (fun p => u p ≤ t)).card:ℝ) / (S n).card := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,he.le⟩
  have hl := dist a (F a) (hd a)
    (fun n => (((S n).filter (fun p => u p < a)).card:ℝ) / (S n).card)
    (fun n => ⟨le_rfl,incl n a⟩)
  have hr := dist b (F b) (hd b)
    (fun n => (((S n).filter (fun p => u p ≤ b)).card:ℝ) / (S n).card)
    (fun n => ⟨incl n b,le_rfl⟩)
  apply (hr.sub hl).congr
  intro n
  rw [← sub_div,← sum_boole,← sum_boole,← sum_boole,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  split_ifs <;> norm_num <;> grind

end HingeCriterion

theorem OMA.solution : OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1.H1 := HingeCriterion.intervals
