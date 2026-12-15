import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R3

import Mathlib
/-! Gauge averaging preserves continuity and stencil support. -/
noncomputable section
namespace LocalPlaquettes
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {g : GaugeGroup} {l : ℕ+}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7804427f856639bb2f7d8be2158aa2fabae8d36d/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H1.lean#L188-L207 (via LTS Wiki)
-- Compactness argument used for the regular Wilson family in PR #208619.
private instance unitaryCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  have hEq : (Matrix.unitaryGroup (Fin (n + 1)) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : Bornology.IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm : A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    exact (CStarRing.norm_of_mem_unitary ⟨Matrix.mem_unitaryGroup_iff'.mp hm, hA⟩).le
  have hc := Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hc
  exact isCompact_iff_compactSpace.mp hc

private instance imageCompact (g : GaugeGroup) : CompactSpace ↥g.image :=
  isCompact_iff_compactSpace.mp g.imageClosed.isCompact

def average (μ : Measure g.image) (f : Configuration g l → ℂ) (U : Configuration g l) :=
  ∫ t : Site l → g.image, f (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
    ∂Measure.pi (fun _ => μ)

theorem invariant (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (f : Configuration g l → ℂ) (s : Site l → g.image) (U : Configuration g l) :
    average μ f (fun e => s e.1 * U e * (s (e.1 + Pi.single e.2 1))⁻¹) = average μ f U := by
  let F := fun t : Site l → g.image =>
    f (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
  have H := integral_mul_left_eq_self (μ := Measure.pi (fun _ => μ)) F s⁻¹
  apply Eq.trans _ H
  apply integral_congr_ae
  filter_upwards with t
  apply congrArg f
  funext e
  simp only [Pi.mul_apply,Pi.inv_apply]
  group

theorem avg_cont (μ : Measure g.image) [IsProbabilityMeasure μ]
    {f : Configuration g l → ℂ} (cf : Continuous f) :
    Continuous (average μ f) := by
  let F := fun (U : Configuration g l) (t : Site l → g.image) =>
    f (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
  have H : Continuous F.uncurry := by
    unfold F Function.uncurry
    fun_prop
  have E := continuous_parametric_integral_of_continuous
    (μ:=Measure.pi fun _ => μ) H isCompact_univ
  rw [Measure.restrict_univ] at E
  exact E

theorem fixed (μ : Measure g.image) [IsProbabilityMeasure μ]
    (f : Configuration g l → ℂ)
    (inv : ∀ (s : Site l → g.image) U,
      f (fun e => s e.1 * U e * (s (e.1 + Pi.single e.2 1))⁻¹) = f U) : average μ f = f := by
  funext U
  have E (t : Site l → g.image) :
      f (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1)) = f U := by
    simpa only [Pi.inv_apply,inv_inv] using inv t⁻¹ U
  unfold average
  simp only [E]
  simp

theorem idempotent (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (f : Configuration g l → ℂ) : average μ (average μ f) = average μ f :=
  fixed μ _ (invariant μ f)

theorem regular_average : ∀ (g : GaugeGroup) (C : WilsonFamily g), ((∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε) ∧
    (∀ N p v x, Continuous (C.insertion N p v x)) ∧
    (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
      let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
      ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
        C.insertion N p v x U = C.insertion N p v x V)) →
    WilsonRegularity ({ C with insertion := fun N p v x U =>
      (∫ t : (Site (C.period p * C.denominator N) → g.image),
        C.insertion N p v x (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
        ∂Measure.pi (fun _ => C.haar)) } : WilsonFamily g) := by
  rintro g C ⟨run,cont,loc⟩
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  constructor
  · exact run
  · intro N p v x
    exact avg_cont C.haar (cont N p v x)
  · intro N p v x t U
    exact invariant C.haar (C.insertion N p v x) t U
  · intro v
    obtain ⟨S,hS⟩ := loc v
    refine ⟨S,?_⟩
    intro N p x sites U V h
    apply integral_congr_ae
    filter_upwards with t
    apply hS N p x
    intro e hs ht
    rw [h e hs ht]
end LocalPlaquettes
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R3.H1 := LocalPlaquettes.regular_average
