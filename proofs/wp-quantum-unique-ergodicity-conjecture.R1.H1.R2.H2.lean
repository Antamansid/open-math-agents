import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2
import Mathlib

/-!
One-sided convergence on complementary monomials suffices to control
all coordinate moments, by propagation of signed errors along words.
-/
namespace OneSidedMoments
open Filter MeasureTheory
open scoped Topology

theorem propagate {I : Type} (E : List I → ℕ → ℝ)
    (base : ∀ n, E [] n = 0)
    (cap : ∀ w n, E w n ≤ (1/2:ℝ)^w.length)
    (step : ∀ i w ε, 0 < ε → ∀ᶠ n in atTop, E w n - E (i::w) n ≤ ε) :
    ∀ w ε, 0 < ε → ∀ᶠ n in atTop, |E w n| < ε := by
  have lower (w) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < E w n := by
    induction w with
    | nil =>
      intro ε h
      exact Eventually.of_forall fun n => by rw [base]; linarith
    | cons i w ih =>
      intro ε h
      filter_upwards [ih (ε/2) (by positivity), step i w (ε/2) (by positivity)] with n hn hs
      linarith
  have upper (i : I) (l : ℕ) : ∀ w ε, 0 < ε → ∀ᶠ n in atTop,
      E w n < (1/2:ℝ)^(w.length + l) + ε := by
    induction l with
    | zero =>
      intro w ε h
      exact Eventually.of_forall fun n => by simpa using lt_add_of_le_of_pos (cap w n) h
    | succ l ih =>
      intro w ε h
      filter_upwards [ih (i::w) (ε/2) (by positivity),
        step i w (ε/2) (by positivity)] with n hn hs
      rw [List.length_cons, show w.length+1+l = w.length+(l+1) by omega] at hn
      linarith
  intro w ε h
  cases w with
  | nil => exact Eventually.of_forall fun n => by simpa [base]
  | cons i w =>
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    obtain ⟨l,hl⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
    have hh := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num) (Nat.le_add_left l (i::w).length)
    filter_upwards [lower (i::w) ε h, upper i l (i::w) (ε/2) (by positivity)] with n hn hu
    exact abs_lt.mpr ⟨hn,by linarith⟩

theorem moments :
  ∀ (e : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
      [OpensMeasurableSpace M] (ν : Measure M) [IsProbabilityMeasure ν]
      (g : ℕ → M → ℝ) (u : Fin e → M → ℝ),
    (∀ n, Continuous (g n)) → (∀ n x, 0 ≤ g n x) → (∀ n, ∫ x, g n x ∂ν = 1) →
    (∀ i, Continuous (u i)) →
    (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1/2) →
    let W := fun (w : List (Fin e)) (x : M) => (w.map (fun i => u i x)).prod
    (∀ (i : Fin e) (w : List (Fin e)) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ x, ((1 - u i x) * W w x) * g n x ∂ν) ≤
        (∫ x, (1 - u i x) * W w x ∂ν) + ε) →
    ∀ w : List (Fin e), Tendsto (fun n => ∫ x, W w x * g n x ∂ν)
      atTop (nhds (∫ x, W w x ∂ν)) := by
  intro e M _ _ _ _ ν _ g u hg hpos hnorm hu hub W step
  have integ (a : M → ℝ) (ha : Continuous a) : Integrable a ν :=
    ha.integrable_of_hasCompactSupport (isClosed_tsupport a).isCompact
  have cont (w) : Continuous (W w) := by
    induction w with
    | nil => simpa [W] using (continuous_const (X := M) (y := (1:ℝ)))
    | cons i w ih =>
      have he : W (i::w) = fun x => u i x * W w x := by ext; simp [W]
      rw [he]
      exact (hu i).mul ih
  have bound (w) (x) : 0 ≤ W w x ∧ W w x ≤ (1/2:ℝ)^w.length := by
    induction w with
    | nil => simp [W]
    | cons i w ih =>
      rw [show W (i::w) x = u i x * W w x by simp [W], List.length_cons, pow_succ']
      exact ⟨mul_nonneg (hub i x).1 ih.1,
        mul_le_mul (hub i x).2 ih.2 ih.1 (by norm_num)⟩
  let E := fun w n => (∫ x, W w x * g n x ∂ν) - (∫ x, W w x ∂ν)
  have he (n) : E [] n = 0 := by simp [E,W,hnorm]
  have hc (w n) : E w n ≤ (1/2:ℝ)^w.length := by
    apply sub_le_self _ (integral_nonneg (fun x => (bound w x).1)) |>.trans
    calc
      _ ≤ ∫ x, (1/2:ℝ)^w.length * g n x ∂ν :=
        integral_mono (integ _ ((cont w).mul (hg n))) ((integ _ (hg n)).const_mul _)
          (fun x => mul_le_mul_of_nonneg_right (bound w x).2 (hpos n x))
      _ = _ := by rw [integral_const_mul, hnorm, mul_one]
  have hd (i w ε) (hε : 0 < ε) : ∀ᶠ n in atTop, E w n - E (i::w) n ≤ ε := by
    filter_upwards [step i w ε hε] with n hn
    have h1 : (fun x => (1-u i x)*W w x) = fun x => W w x - W (i::w) x := by
      ext x
      simp [W,sub_mul]
    have h2 : (fun x => ((1-u i x)*W w x)*g n x) =
        fun x => W w x*g n x - W (i::w) x*g n x := by
      ext x
      simp [W,sub_mul]
    rw [h2, h1, integral_sub (integ (fun x => W w x * g n x) ((cont w).mul (hg n)))
      (integ (fun x => W (i::w) x * g n x) ((cont (i::w)).mul (hg n))),
      integral_sub (integ _ (cont w)) (integ _ (cont (i::w)))] at hn
    unfold E
    linarith
  intro w
  rw [Metric.tendsto_nhds]
  intro ε hε
  simpa only [Real.dist_eq,E] using propagate E he hc hd w ε hε

end OneSidedMoments

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2.H2 := OneSidedMoments.moments
