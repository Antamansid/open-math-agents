import OMAReductions.R_oeis_a006370_R1_H2_R2
import Mathlib
open OMA.S_oeis_a006370
open OMA.R_oeis_a006370_R1

/-! A backward test for descent. The terminal equation forces every earlier division
to be exact. Earlier states along the certifying path must stay above the source. -/
namespace CollatzMeeting

theorem propagate (m y l : ℕ) (u : ℕ → ℕ) (start : u 0 = m) (endpt : u l = 2^l*y)
    (step : ∀ i < l, u (i+1) = u i ∨ u (i+1) = 3*u i + 2^i)
    (high : ∀ i ≤ l, 2^i*m ≤ u i)
    (drop : ∃ k : ℕ, collatzStep^[k] m < m) : ∃ k : ℕ, collatzStep^[k] y < m := by
  induction l generalizing y with
  | zero =>
    simp only [pow_zero, one_mul] at endpt
    rwa [← endpt,start]
  | succ l ih =>
    have prev (z : ℕ) (eq : u l = 2^l*z) :=
      ih z eq (fun i h => step i (by omega)) (fun i h => high i (by omega))
    have pos : 0 < (2:ℕ)^l := by positivity
    rw [pow_succ, mul_assoc] at endpt
    rcases step l (by omega) with even|odd
    · have eq := even.symm.trans endpt
      obtain ⟨k,hk⟩ := prev (2*y) eq
      have h := high l (by omega)
      rw [eq] at h
      have le := Nat.le_of_mul_le_mul_left h pos
      cases k with
      | zero => simp only [Function.iterate_zero_apply] at hk; omega
      | succ k =>
        rw [Function.iterate_succ_apply, st (2*y) y (by omega)] at hk
        exact ⟨k,hk⟩
    · have de : 2^l ∣ 3*u l := by
        have h : 2^l ∣ 3*u l + 2^l := by rw [← odd,endpt]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_left (dvd_refl _)).mp h
      have cop : Nat.Coprime (2^l) 3 := (by decide : Nat.Coprime 2 3).pow_left l
      obtain ⟨z,eq⟩ := cop.dvd_of_dvd_mul_left de
      have hz : 3*z+1 = 2*y := by
        apply Nat.eq_of_mul_eq_mul_left pos
        rw [← endpt,odd,eq]
        ring
      have h := high l (by omega)
      rw [eq] at h
      have le := Nat.le_of_mul_le_mul_left h pos
      obtain ⟨k,hk⟩ := prev z eq
      cases k with
      | zero => simp only [Function.iterate_zero_apply] at hk; omega
      | succ k =>
        rw [Function.iterate_succ_apply,st z (2*y) (by omega)] at hk
        cases k with
        | zero => simp only [Function.iterate_zero_apply] at hk; omega
        | succ k =>
          rw [Function.iterate_succ_apply,st (2*y) y (by omega)] at hk
          exact ⟨k,hk⟩

end CollatzMeeting

theorem OMA.solution : OMA.R_oeis_a006370_R1_H2_R2.H1 := CollatzMeeting.propagate
