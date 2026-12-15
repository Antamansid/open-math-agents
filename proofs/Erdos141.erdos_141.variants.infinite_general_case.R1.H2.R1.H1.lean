import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1

import Mathlib

/-! Completing a finite admissible pattern to force prescribed composite translates. -/
namespace ForceGaps
open Finset
theorem large (A : Finset ℕ) (p : ℕ) (hp : A.card < p) :
    ∃ r < p, ∀ a ∈ A, a % p ≠ r := by
  obtain ⟨r,h,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image (fun a => a%p)).card < (range p).card by rw [card_range];exact card_image_le.trans_lt hp)
  exact ⟨r,mem_range.mp h,fun a ha eq => ne (mem_image.mpr ⟨a,ha,eq⟩)⟩

theorem admissible : ∀ k : ℕ, 3 ≤ k →
    let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
    1 < d ∧ ∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ (range k).image (fun i => i*d), a%p ≠ r := by
  intro k hk d
  have div (p) (hp : Nat.Prime p) (le : p ≤ k) : p ∣ d :=
    dvd_prod_of_mem (fun q => q) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,le⟩,hp⟩)
  have pos : 0 < d := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  refine ⟨Nat.le_of_dvd pos (div 2 Nat.prime_two (by omega)),?_⟩
  intro p hp
  by_cases le : p ≤ k
  · refine ⟨1,hp.one_lt,?_⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (div p hp le) i)]
    decide
  apply large
  exact card_image_le.trans_lt (by rw [card_range];omega)

end ForceGaps

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1.H1 := ForceGaps.admissible
