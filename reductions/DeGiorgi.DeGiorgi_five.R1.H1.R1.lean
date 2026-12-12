import OMAReductions.R_DeGiorgi_DeGiorgi_five_R1

/-! Positive vertical crossing and a local estimate for the Allen-Cahn equation. -/
open ContDiff EuclideanGeometry InnerProductSpace Metric Filter Set
open scoped Gradient Laplacian Topology
open OMA.R_DeGiorgi_DeGiorgi_five_R1

namespace OMA.R_DeGiorgi_DeGiorgi_five_R1_H1_R1

/-- Each vertical line meets the positive phase. Heights can depend on the line. -/
def H1 : Prop :=
  ∀ u : (ℝ^5) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ x, ∃ t : ℝ, 0 < u (x + t • EuclideanSpace.single (0 : Fin 5) 1)

/-- A finite-ball estimate. No monotonicity or uniform lower bound is required. -/
def H2 : Prop :=
  ∀ u : (ℝ^5) → ℝ, DeGiorgi.IsBoundedSolution u → ∀ R : ℝ, 0 < R →
    (∀ y ∈ closedBall (0 : ℝ^5) R, 0 < u y) →
    2 * R^2 * (1 - (u 0)^2) ≤ 49

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_five_R1.H1 := by
  intro cross localBound u reg bdd eq pos
  have hu : DeGiorgi.IsBoundedSolution u := ⟨reg,bdd,eq⟩
  have hd : DeGiorgi.HasPositiveDeriv u := pos
  let e : ℝ^5 := EuclideanSpace.single 0 1
  refine ⟨1,fun x => ?_⟩
  let s := ⨆ t : ℝ, u (x + t • e)
  have sup (t : ℝ) : u (x + t • e) ≤ s := le_ciSup (bddAbove_line hu x) t
  obtain ⟨t,ht⟩ := cross u hu hd x
  have hs : 0 < s := ht.trans_le (sup t)
  apply le_antisymm (sup_bounds hu hd x).2
  change 1 ≤ s
  by_contra! h
  have gap : 0 < 1-s^2 := by nlinarith
  let R := Real.sqrt (25/(1-s^2))
  have hr : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have val : R^2 * (1-s^2) = 25 := by
    unfold R
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ gap.ne']
  let U (a : ℝ) := {y : ℝ^5 | 0 < u (y + a • e)}
  have op (a : ℝ) : IsOpen (U a) :=
    isOpen_lt continuous_const (reg.continuous.comp (continuous_id.add continuous_const))
  have cov : closedBall x R ⊆ ⋃ a, U a := by
    intro y _
    obtain ⟨a,ha⟩ := cross u hu hd y
    exact mem_iUnion.mpr ⟨a,ha⟩
  obtain ⟨A,sub⟩ := (isCompact_closedBall x R).elim_finite_subcover U op cov
  obtain ⟨T,top⟩ := A.bddAbove
  let v (y : ℝ^5) := u (y + (x + T • e))
  have positive (y : ℝ^5) (hy : y ∈ closedBall (0 : ℝ^5) R) : 0 < v y := by
    have mem : y+x ∈ closedBall x R := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    obtain ⟨a,ha,hpos⟩ := mem_iUnion₂.mp (sub mem)
    have hmono := (strictMono_line hu hd (y+x)).monotone (show a ≤ T from top ha)
    unfold v
    rw [← add_assoc]
    exact lt_of_lt_of_le hpos hmono
  have bound := localBound v (shift_solution hu (x + T • e)) R hr positive
  have v0 : 0 < v 0 := positive 0 (mem_closedBall_self hr.le)
  have vs : v 0 ≤ s := by simpa [v] using sup T
  have key := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0.le vs 2) (sq_nonneg R)
  linarith

end OMA.R_DeGiorgi_DeGiorgi_five_R1_H1_R1

