import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2
import Mathlib

/-!
Coordinate moments determine weak convergence on a compact space.
The induction invariant for an algebra element a is that multiplication
by a preserves convergence against every finite coordinate word.
-/
namespace OneSidedMoments
open Filter MeasureTheory
open scoped Topology

theorem density :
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
      atTop (nhds (∫ x, a x ∂ν)) := by
  intro e M _ _ _ _ ν _ g u hg hpos hnorm hu hsep W hW
  let U := fun i : Fin e => (⟨u i,hu i⟩ : C(M,ℝ))
  let A := Algebra.adjoin ℝ (Set.range U)
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ : ∃ i, u i x ≠ u i y := by
      by_contra! h'
      exact h (hsep x y h')
    exact ⟨u i,⟨U i, Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,hi⟩
  have intg (a : M → ℝ) (ha : Continuous a) : Integrable a ν :=
    ha.integrable_of_hasCompactSupport (isClosed_tsupport a).isCompact
  have hw (w) : Continuous (W w) := by
    induction w with
    | nil => simpa [W] using (continuous_const (X := M) (y := (1:ℝ)))
    | cons i w ih =>
      have he : W (i::w) = fun x => u i x * W w x := by ext; simp [W]
      rw [he]
      exact (hu i).mul ih
  let Good := fun b : C(M,ℝ) => ∀ w : List (Fin e),
    Tendsto (fun n => ∫ x, b x * W w x * g n x ∂ν) atTop (nhds (∫ x, b x * W w x ∂ν))
  have hadd (a b : C(M,ℝ)) (ha : Good a) (hb : Good b) : Good (a+b) := by
    intro w
    have h1 (b : C(M,ℝ)) : Integrable (fun x => b x * W w x) ν :=
      intg _ (b.continuous.mul (hw w))
    have h2 (b : C(M,ℝ)) (n) : Integrable (fun x => b x * W w x * g n x) ν :=
      intg _ ((b.continuous.mul (hw w)).mul (hg n))
    simp only [ContinuousMap.add_apply, add_mul, integral_add (h1 a) (h1 b),
      integral_add (h2 a _) (h2 b _)]
    exact (ha w).add (hb w)
  have closed (a : C(M,ℝ)) (ha : a ∈ A) : ∀ b : C(M,ℝ), Good b → Good (a*b) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      intro b hb w
      simpa only [W,List.map_cons,List.prod_cons,ContinuousMap.mul_apply,U,
        ContinuousMap.coe_mk,mul_assoc,mul_left_comm,mul_comm] using hb (i::w)
    | algebraMap r =>
      intro b hb w
      change Tendsto (fun n => ∫ x, r * b x * W w x * g n x ∂ν) atTop
        (nhds (∫ x, r * b x * W w x ∂ν))
      simpa only [mul_assoc, integral_const_mul] using (hb w).const_mul r
    | add a b _ _ ha hb =>
      intro c hc
      rw [add_mul]
      exact hadd _ _ (ha c hc) (hb c hc)
    | mul a b _ _ ha hb =>
      intro c hc
      rw [mul_assoc]
      exact ha _ (hb _ hc)
  have h1 : Good 1 := fun w => by simpa using hW w
  apply OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.approx_tendsto ν g hg hpos hnorm
    (fun b => ∃ a : C(M,ℝ), a ∈ A ∧ b = ⇑a)
  · rintro b ⟨a,ha,rfl⟩
    exact ⟨a.continuous,by simpa [W] using (closed a ha 1 h1 [])⟩
  · intro a ha ε hε
    obtain ⟨b,hb⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A sep a ha ε hε
    exact ⟨b.val,⟨b.val,b.property,rfl⟩,fun x => by
      rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using hb x⟩

end OneSidedMoments

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R2.H3 := OneSidedMoments.density
