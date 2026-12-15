import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib
/-! Remove the invariance condition on individual input observables by averaging
over independent site variables before forming the correlation functions.
The continuum conditions still concern the averaged family. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R3
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter

def H1 : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g), ((∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε) ∧
    (∀ N p v x, Continuous (C.insertion N p v x)) ∧
    (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
      let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
      ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
        C.insertion N p v x U = C.insertion N p v x V)) →
    WilsonRegularity ({ C with insertion := fun N p v x U =>
      (∫ t : (Site (C.period p * C.denominator N) → g.image),
        C.insertion N p v x (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
        ∂Measure.pi (fun _ => C.haar)) } : WilsonFamily g)

def H2 : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, ((∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε) ∧
    (∀ N p v x, Continuous (C.insertion N p v x)) ∧
    (∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
      let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
      ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
        C.insertion N p v x U = C.insertion N p v x V)) ∧
    let D : WilsonFamily g := { C with insertion := fun N p v x U =>
      (∫ t : (Site (C.period p * C.denominator N) → g.image),
        C.insertion N p v x (fun e => (t e.1)⁻¹ * U e * t (e.1 + Pi.single e.2 1))
        ∂Measure.pi (fun _ => C.haar)) }
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy D, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H1 := by
  intro average build g hg
  obtain ⟨C,hC,h⟩ := build g hg
  exact ⟨_,average g C hC,h⟩
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R3
