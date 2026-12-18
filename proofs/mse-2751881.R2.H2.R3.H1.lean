import OMAReductions.R_mse_2751881_R2_H2_R3
import Mathlib

/-! For odd targets, orient one coordinate to be divisible by 4, 8 or 16.
The two rotations of norm 125 have respective coordinates (2,11) and (10,5). -/

namespace FourCubesOdd
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a4ca6e1ba8068a09823df4978631557f26039da/reductions/mse-2751881.R2.H2.R2.lean#L26-L39 (via LTS Wiki)
private theorem oddCoordinates {norm : ℕ} (residue : norm % 8 = 1)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ first second : ℕ, norm = first^2 + second^2 ∧ first % 2 = 1 ∧ second % 4 = 0 := by
  obtain ⟨first, second, equality⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  have table : ∀ left right : Fin 8, (left.val^2 + right.val^2) % 8 = 1 →
      (left.val % 2 = 1 ∧ right.val % 4 = 0) ∨ (right.val % 2 = 1 ∧ left.val % 4 = 0) := by decide
  have congruent := ((Nat.mod_modEq first 8).pow 2).add ((Nat.mod_modEq second 8).pow 2)
  have reduced : ((first % 8)^2 + (second % 8)^2) % 8 = 1 := Eq.trans congruent (equality ▸ residue)
  have bits := table ⟨first % 8, by omega⟩ ⟨second % 8, by omega⟩ reduced
  change ((first%8)%2=1 ∧ (second%8)%4=0) ∨ ((second%8)%2=1 ∧ (first%8)%4=0) at bits
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] at bits
  rcases bits with forward | backward
  · exact ⟨first, second, equality, forward⟩
  · exact ⟨second, first, equality.trans (Nat.add_comm ..), backward⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a4ca6e1ba8068a09823df4978631557f26039da/reductions/mse-2751881.R2.H2.R2.lean#L26-L39 (via LTS Wiki)
private theorem fiveCoordinates {norm : ℕ} (residue : norm % 8 = 5)
    (factors : ∀ prime ∈ norm.primeFactors, prime % 4 = 3 → Even (padicValNat prime norm)) :
    ∃ first second : ℕ, norm = first^2 + second^2 ∧ first % 2 = 1 ∧ second % 4 = 2 := by
  obtain ⟨first, second, equality⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  have table : ∀ left right : Fin 8, (left.val^2 + right.val^2) % 8 = 5 →
      (left.val % 2 = 1 ∧ right.val % 4 = 2) ∨ (right.val % 2 = 1 ∧ left.val % 4 = 2) := by decide
  have congruent := ((Nat.mod_modEq first 8).pow 2).add ((Nat.mod_modEq second 8).pow 2)
  have reduced : ((first % 8)^2 + (second % 8)^2) % 8 = 5 := Eq.trans congruent (equality ▸ residue)
  have bits := table ⟨first % 8, by omega⟩ ⟨second % 8, by omega⟩ reduced
  change ((first%8)%2=1 ∧ (second%8)%4=2) ∨ ((second%8)%2=1 ∧ (first%8)%4=2) at bits
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] at bits
  rcases bits with forward | backward
  · exact ⟨first, second, equality, forward⟩
  · exact ⟨second, first, equality.trans (Nat.add_comm ..), backward⟩

end FourCubesOdd

open FourCubesOdd

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mse_2751881_R2_H2_R3.H1 := by
  intro b D M chart factors
  rcases chart with ⟨rfl,rfl,hm⟩|⟨rfl,rfl,hm⟩|⟨rfl,rfl,hm⟩
  · obtain ⟨x,y,e,hx,hy⟩ := oddCoordinates hm factors
    obtain ⟨z,hz⟩ : 4 ∣ (y:ℤ) := by omega
    refine ⟨x,2*z,by omega,by omega,?_⟩
    rw [show ((2:ℕ):ℤ)*(2*z)=y by omega]
    simpa using (show (M:ℤ)=(x:ℤ)^2+(y:ℤ)^2 by exact_mod_cast e)
  · obtain ⟨a,c,eq,ha,hc⟩ := fiveCoordinates hm factors
    let x := (a:ℤ)
    let y := (c:ℤ)
    have hx : x%2=1 := by unfold x; omega
    have hy : y%4=2 := by unfold y; omega
    have e : (M:ℤ) = x^2 + y^2 := by unfold x y; exact_mod_cast eq
    have cover : 8 ∣ 2*x+y ∨ 8 ∣ 2*x-y := by omega
    rcases cover with h|h
    · obtain ⟨z,hz⟩ : (8:ℤ) ∣ 2*x+y := h
      refine ⟨x-2*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (4:ℤ)*(2*z)=2*x+y by omega]
      linear_combination 5*e
    · obtain ⟨z,hz⟩ : (8:ℤ) ∣ 2*x-y := h
      refine ⟨x+2*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (4:ℤ)*(2*z)=2*x-y by omega]
      linear_combination 5*e
  · obtain ⟨a,c,eq,ha,hc⟩ := fiveCoordinates hm factors
    let x := (a:ℤ)
    let y := (c:ℤ)
    have hx : x%2=1 := by unfold x; omega
    have hy : y%4=2 := by unfold y; omega
    have e : (M:ℤ) = x^2 + y^2 := by unfold x y; exact_mod_cast eq
    have cover : 16 ∣ 2*x+11*y ∨ 16 ∣ 2*x-11*y ∨ 16 ∣ 10*x+5*y ∨ 16 ∣ 10*x-5*y := by
      have hxx : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
      have hyy : y%16=2 ∨ y%16=6 ∨ y%16=10 ∨ y%16=14 := by omega
      rcases hxx with h₁|h₁|h₁|h₁ <;> rcases hyy with h₂|h₂|h₂|h₂ <;> omega
    rcases cover with h|h|h|h
    · obtain ⟨z,hz⟩ : (16:ℤ) ∣ 2*x+11*y := h
      refine ⟨11*x-2*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (8:ℤ)*(2*z)=2*x+11*y by omega]
      linear_combination 125*e
    · obtain ⟨z,hz⟩ : (16:ℤ) ∣ 2*x-11*y := h
      refine ⟨11*x+2*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (8:ℤ)*(2*z)=2*x-11*y by omega]
      linear_combination 125*e
    · obtain ⟨z,hz⟩ : (16:ℤ) ∣ 10*x+5*y := h
      refine ⟨5*x-10*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (8:ℤ)*(2*z)=10*x+5*y by omega]
      linear_combination 125*e
    · obtain ⟨z,hz⟩ : (16:ℤ) ∣ 10*x-5*y := h
      refine ⟨5*x+10*y, 2*z, by omega, by omega, ?_⟩
      push_cast
      rw [show (8:ℤ)*(2*z)=10*x-5*y by omega]
      linear_combination 125*e
