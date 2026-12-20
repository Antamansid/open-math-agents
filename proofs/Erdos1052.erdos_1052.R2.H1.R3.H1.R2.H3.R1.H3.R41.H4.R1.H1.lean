import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1

/-! Odd factors cancel against the two boundary gcds. -/
namespace OddCut
open OMA.R_Erdos1052_erdos_1052_R2 Finset

lemma keep {a x y : ℕ} (h : a ∣ x*y) : a ∣ x * a.gcd y := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) h

theorem cut : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1.H1 := by
  intro A V L U k hA hV ho hd h hratio
  obtain ⟨w,rfl⟩ := hd
  rw [mul_assoc, mul_assoc] at h
  have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by simp [e] at hV)
  have he := ((Nat.coprime_two_left.mpr ho).pow_left k).symm.dvd_of_dvd_mul_left h
  rw [← mul_assoc] at he
  have h₁ := keep he
  rw [mul_right_comm w] at h₁
  have h₂ := keep h₁
  rw [mul_assoc, mul_comm (A.gcd U)] at h₂
  have hl := Nat.le_of_dvd
    (Nat.mul_pos hw (Nat.mul_pos (Nat.gcd_pos_of_pos_left L hA) (Nat.gcd_pos_of_pos_left U hA))) h₂
  apply (Nat.mul_le_mul_right_iff hw).mp
  calc
    _ = 3*(2^k*w) := by ring
    _ ≤ 4*A := hratio
    _ ≤ _ := by convert Nat.mul_le_mul_left 4 hl using 1; ring

end OddCut

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1.H1 :=
  OddCut.cut
