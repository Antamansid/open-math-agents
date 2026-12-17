import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2

/-! Separate all configurations realizing the minimum permitted distance.
A unit pair places the whole set on perpendicular axes, permitting a
uniform bound with an explicit threshold. -/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1

open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ A : Finset ℝ², Erdos100.DistancesSeparated A → 68 ≤ A.card →
    ∀ u ∈ A, ∀ v ∈ A, dist u v=1 →
      (A.card:ℝ)-1 ≤ Metric.diam (A:Set ℝ²)

def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (∀ p∈A, ∀ q∈A, p≠q → 1 < dist p q) →
    Metric.diam (A : Set ℝ²) ≥ (n : ℝ)-1

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R2.H1 := by
  intro unit strict
  filter_upwards [strict, Filter.eventually_ge_atTop (68:ℕ)] with n hs hn
  intro A hcard hsep hnc hfew
  apply Classical.byContradiction
  intro hb
  apply hb
  apply hs A hcard hsep hnc hfew
  intro p hp q hq hne
  have hh := hsep p q p p hp hq hp hp (by simpa using hne)
  have hlo : 1 ≤ dist p q := by simpa [abs_of_nonneg dist_nonneg] using hh
  refine lt_of_le_of_ne hlo ?_
  intro he
  apply hb
  rw [← hcard]
  exact unit A hsep (by omega) p hp q hq he.symm

end OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1
