import OMAReductions.R_oeis_a225053_R1

/-! Isolate the fourth height by a certificate for its fractional part.
Subsequent heights only require separation from logarithms of integers. -/
namespace OMA.R_oeis_a225053_R1_H3_R1
open OMA.S_oeis_a225053

def H1 : Prop := ∃ m : ℕ,
    221202999792117653 ≤ (tower 4 - m) * 10^18 ∧
    (tower 4 - m) * 10^18 < 221202999792117654

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ m : ℕ, 2 ≤ m → tower n ≠ Real.log m

theorem main : H1 → H2 → OMA.R_oeis_a225053_R1.H3 := by
  rintro ⟨m,l,r⟩ h n hn z hz
  rcases hn.eq_or_lt with he|hl
  · subst n
    rw [hz] at l r
    have a : (m:ℝ) < z := by linarith
    have b : (z:ℝ) < (m:ℝ)+1 := by linarith
    have u : (m:ℤ) < z := by exact_mod_cast a
    have v : z < (m:ℤ)+1 := by exact_mod_cast b
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [tower] at hz
    have p : 0 < tower k := by
      cases k with
      | zero => rw [tower]; norm_num
      | succ i => rw [tower]; exact Real.exp_pos _
    have q : (1:ℝ) < z := hz ▸ Real.one_lt_exp_iff.mpr p
    have g : (1:ℤ) < z := by exact_mod_cast q
    apply h k (by omega) z.toNat (by omega)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ z),← hz,Real.log_exp]

end OMA.R_oeis_a225053_R1_H3_R1

