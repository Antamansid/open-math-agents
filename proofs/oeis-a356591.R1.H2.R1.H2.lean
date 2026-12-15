import OMAReductions.R_oeis_a356591_R1_H2_R1

open OMA.S_oeis_a356591
namespace GoldenInterval
open Real
theorem window (u v : ℕ) (hv : 0 < v) (size : (u=1 ∧ v=1) ∨ 3 ≤ u)
    (bound : |(u:ℝ)^2-goldenRatio*(v:ℝ)^2| < 4) :
    InA354513 v ↔ goldenRatio-2 < (u:ℝ)^2-goldenRatio*(v:ℝ)^2 ∧
      (u:ℝ)^2-goldenRatio*(v:ℝ)^2 ≤ goldenRatio-1 := by
  let X := ((v:ℝ)^2+1)*goldenRatio
  have g := one_lt_goldenRatio
  have h := goldenRatio_lt_two
  have vv : (1:ℝ) ≤ v := by exact_mod_cast hv
  have Xlo : 2 < X := by unfold X; nlinarith [sq_nonneg ((v:ℝ)-1)]
  have fl : 1 ≤ ⌊X⌋₊ := (Nat.le_floor (by norm_num; linarith : ((1:ℕ):ℝ) ≤ X))
  have eq (z : ℕ) :
      ⌊X⌋₊ - 1 = z*z ↔ goldenRatio-2 < (z:ℝ)^2-goldenRatio*(v:ℝ)^2 ∧
        (z:ℝ)^2-goldenRatio*(v:ℝ)^2 ≤ goldenRatio-1 := by
    rw [show (⌊X⌋₊ - 1 = z*z) ↔ (⌊X⌋₊ = z*z+1) by omega,
      Nat.floor_eq_iff (by linarith : 0 ≤ X)]
    unfold X
    push_cast
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> nlinarith
  constructor
  · rintro ⟨_,z,hz⟩
    have hz' := (eq z).mp hz
    have same : z = u := by
      rcases size with ⟨rfl,rfl⟩|hs
      · have : z < 2 := by
          by_contra! h2
          have H : (2:ℝ) ≤ z := by exact_mod_cast h2
          norm_num at hz'
          nlinarith
        by_contra ne
        rw [show z=0 by omega] at hz'
        norm_num at hz'
        linarith
      · have both := abs_lt.mp bound
        have u3 : (3:ℝ) ≤ u := by exact_mod_cast hs
        rcases lt_trichotomy z u with lt|e|lt
        · have step : (z:ℝ)+1 ≤ u := by exact_mod_cast lt
          nlinarith [Nat.cast_nonneg (α:=ℝ) z]
        · exact e
        have step : (u:ℝ)+1 ≤ z := by exact_mod_cast lt
        nlinarith
    rwa [same] at hz'
  · intro H
    exact ⟨hv,u,(eq u).mpr H⟩
end GoldenInterval

theorem OMA.solution : OMA.R_oeis_a356591_R1_H2_R1.H2 := GoldenInterval.window
