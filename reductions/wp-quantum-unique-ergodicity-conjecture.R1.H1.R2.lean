import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1
import Mathlib

/-!
It suffices to rule out positive excess for a countable family of
nonnegative tests. Take uᵢ = 1/(2+exp(xᵢ)) on the given embedding.
The tests are (1-uᵢ) times coordinate monomials, with repetition allowed.
There is just one complementary factor. H2 recovers both sides of
moment convergence by telescoping down a geometric tail. H3 passes from
moments to arbitrary continuous observables by Stone-Weierstrass.
-/
namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2
open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
    let ν := (μ Set.univ)⁻¹ • μ
    let g := fun (n : ℕ) (x : M) => (f n x)^2
    let u := fun (i : Fin e) (x : M) => (2 + Real.exp (embed x i))⁻¹
    let W := fun (w : List (Fin e)) (x : M) => (w.map (fun i => u i x)).prod
    ∀ (i : Fin e) (w : List (Fin e)) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ x, ((1 - u i x) * W w x) * g n x ∂ν) ≤
        (∫ x, (1 - u i x) * W w x ∂ν) + ε

def H2 : Prop :=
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
      atTop (nhds (∫ x, W w x ∂ν))

def H3 : Prop :=
  ∀ (e : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
      [OpensMeasurableSpace M] (ν : Measure M) [IsProbabilityMeasure ν]
      (g : ℕ → M → ℝ) (u : Fin e → M → ℝ),
    (∀ n, Continuous (g n)) → (∀ n x, 0 ≤ g n x) → (∀ n, ∫ x, g n x ∂ν = 1) →
    (∀ i, Continuous (u i)) →
    (∀ x y, (∀ i, u i x = u i y) → x = y) →
    let W := fun (w : List (Fin e)) (x : M) => (w.map (fun i => u i x)).prod
    (∀ w : List (Fin e), Tendsto (fun n => ∫ x, W w x * g n x ∂ν)
      atTop (nhds (∫ x, W w x ∂ν))) →
    ∀ a : M → ℝ, Continuous a → Tendsto (fun n => ∫ x, a x * g n x ∂ν)
      atTop (nhds (∫ x, a x ∂ν))

theorem main : H1 → H2 → H3 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.H1 := by
  intro probe moments dense d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm a ha
  let ν := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩
  let g := fun (n : ℕ) (x : M) => (f n x)^2
  let u := fun (i : Fin e) (x : M) => (2 + Real.exp (embed x i))⁻¹
  have hgc (n) : Continuous (g n) := (heig n).1.continuous.pow 2
  have hgn (n x) : 0 ≤ g n x := sq_nonneg _
  have huc (i) : Continuous (u i) := by
    have hc : Continuous (fun x => embed x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin e => ℝ) i).comp hemb.isEmbedding.continuous
    have hg : Continuous (fun x => (2 : ℝ) + Real.exp (embed x i)) :=
      continuous_const.add (Real.continuous_exp.comp hc)
    exact hg.inv₀ (fun x => (show (0:ℝ) < 2 + Real.exp (embed x i) by positivity).ne')
  have hub (i x) : 0 ≤ u i x ∧ u i x ≤ 1/2 := by
    unfold u
    rw [← one_div]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_pos (embed x i)])⟩
  have hinj (x y : M) (h : ∀ i, u i x = u i y) : x = y := by
    apply hemb.isEmbedding.injective
    ext i
    exact Real.exp_injective (add_left_cancel (inv_inj.mp (h i)))
  exact dense e M ν g u hgc hgn hnorm huc hinj
    (moments e M ν g u hgc hgn hnorm huc hub
      (probe d e hd M embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm)) a ha.continuous

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2
