import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1

import Mathlib

/-! Small-square and large-square estimates for intervals of length 16L.
We count positions, so multiple prime factors at a single position cause no overcount. -/
open scoped Classical
open Finset
namespace ShortSquares
theorem distinct : ∀ x L : ℕ, 4 ≤ L → ∀ A ⊆ Ioc x (x+16*L),
    (∀ y ∈ A, ∃ p : ℕ, p.Prime ∧ 2*L < p ∧ p*p ∣ y) →
    ∃ g : ℕ → ℕ, Set.InjOn g ↑A ∧
      ∀ y ∈ A, (g y).Prime ∧ 2*L < g y ∧ g y*g y ∣ y := by
  intro x L hl A sub all
  choose f hf using all
  let g : ℕ → ℕ := fun y => if hy : y ∈ A then f y hy else 0
  have spec (y) (hy : y ∈ A) : (g y).Prime ∧ 2*L < g y ∧ g y*g y ∣ y := by
    simpa only [g,dif_pos hy] using hf y hy
  refine ⟨g,?_,spec⟩
  · have ordered (y z : ℕ) (hy : y ∈ A) (hz : z ∈ A) (lt : y < z) (eq : g y = g z) : False := by
      obtain ⟨_,large,d⟩ := spec y hy
      have e := (spec z hz).2.2
      rw [← eq] at e
      have bound := Nat.le_of_dvd (by omega : 0 < z-y) (Nat.dvd_sub e d)
      have lo := (mem_Ioc.mp (sub hy)).1
      have hi := (mem_Ioc.mp (sub hz)).2
      have : 16*L ≤ g y * g y := by nlinarith
      omega
    intro y hy z hz eq
    rcases lt_trichotomy y z with lt|rfl|gt
    · exact (ordered _ _ hy hz lt eq).elim
    · rfl
    exact (ordered _ _ hz hy gt eq.symm).elim

end ShortSquares

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1.H2 := ShortSquares.distinct
