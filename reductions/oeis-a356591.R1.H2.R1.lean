import OMAReductions.R_oeis_a356591_R1

/-!
For the specific quartic irrational, use the signed quadratic defect
D(k) = p(k)^2 - phi*q(k)^2. The exact window for the denominator test has
length one. Its positive part has length phi-1. The distributional premise
is specific to this number and is not supplied by an almost-everywhere result.
-/
namespace OMA.R_oeis_a356591_R1_H2_R1
open OMA.S_oeis_a356591 Real Filter

/-- Sign and a uniform bound from the continued fraction recurrences. -/
def H1 : Prop := ∀ k : ℕ,
    0 < q k ∧ ((p k=1 ∧ q k=1) ∨ 3 ≤ p k) ∧
    |(p k:ℝ)^2-goldenRatio*(q k:ℝ)^2| < 4 ∧
    (Odd k ↔ 0 < (p k:ℝ)^2-goldenRatio*(q k:ℝ)^2)

/-- Nearby squares cannot yield any additional hits. -/
def H2 : Prop :=
  ∀ u v : ℕ, 0 < v → ((u=1 ∧ v=1) ∨ 3 ≤ u) →
    |(u:ℝ)^2-goldenRatio*(v:ℝ)^2| < 4 →
    (InA354513 v ↔ goldenRatio-2 < (u:ℝ)^2-goldenRatio*(v:ℝ)^2 ∧
      (u:ℝ)^2-goldenRatio*(v:ℝ)^2 ≤ goldenRatio-1)

/-- Local linear distribution of signed defects, with unspecified positive intensity. -/
def H3 : Prop :=
  let D := fun k : ℕ => (p k:ℝ)^2-goldenRatio*(q k:ℝ)^2
  ∃ L : ℝ, 0 < L ∧ ∀ l r : ℝ, -1 ≤ l → l < r → r ≤ 1 →
    Tendsto (fun N : ℕ => ({k : ℕ | k ≤ N ∧ l < D k ∧ D k ≤ r}.ncard : ℝ) / (N+1:ℝ))
      atTop (nhds (L*(r-l)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a356591_R1.H2 := by
  intro cf window dist
  let D := fun k : ℕ => (p k:ℝ)^2-goldenRatio*(q k:ℝ)^2
  obtain ⟨L,hL,h⟩ := dist
  have g := one_lt_goldenRatio
  have u := goldenRatio_lt_two
  have mem (k : ℕ) : k ∈ S ↔ goldenRatio-2 < D k ∧ D k ≤ goldenRatio-1 :=
    window _ _ (cf k).1 (cf k).2.1 (cf k).2.2.1
  have sign (k : ℕ) : Odd k ↔ 0 < D k := (cf k).2.2.2
  have top (N : ℕ) : {k | k ∈ S ∧ k ≤ N ∧ Odd k} =
      {k : ℕ | k ≤ N ∧ 0 < D k ∧ D k ≤ goldenRatio-1} := by
    ext k
    simp only [Set.mem_ofPred,mem,sign]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.2.1],h.2.2⟩,h.1,h.2.1⟩⟩
  have bot (N : ℕ) : {k | k ∈ S ∧ k ≤ N} =
      {k : ℕ | k ≤ N ∧ goldenRatio-2 < D k ∧ D k ≤ goldenRatio-1} := by
    ext k
    simp only [Set.mem_ofPred,mem,and_comm]
  have low := h (goldenRatio-2) (goldenRatio-1) (by linarith) (by linarith) (by linarith)
  have high := h 0 (goldenRatio-1) (by linarith) (by linarith) (by linarith)
  rw [show goldenRatio-1-(goldenRatio-2)=1 by ring,mul_one] at low
  have quotient := high.div low hL.ne'
  have ratio : L*(goldenRatio-1-0)/L = goldenRatio⁻¹ := by
    rw [sub_zero,mul_div_cancel_left₀ _ hL.ne',← one_div,eq_div_iff goldenRatio_pos.ne']
    nlinarith [goldenRatio_sq]
  rw [ratio] at quotient
  apply quotient.congr'
  filter_upwards with N
  rw [top,bot]
  exact div_div_div_cancel_right₀ (by positivity : (N:ℝ)+1 ≠ 0) _ _
end OMA.R_oeis_a356591_R1_H2_R1
