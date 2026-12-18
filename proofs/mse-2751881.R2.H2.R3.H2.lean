import OMAReductions.R_mse_2751881_R2_H2_R3
import Mathlib

/-! For even targets both coordinates must be odd. Rotate modulo 5 or 7
to obtain a multiple of the requested odd factor. -/

namespace FourCubesEven

private theorem residue (m a c d : ℕ) (h : m = a^2+c^2) :
    ((a%d)^2+(c%d)^2)%d = m%d := by
  rw [h]
  exact ((Nat.mod_modEq a d).pow 2).add ((Nat.mod_modEq c d).pow 2)

private theorem odd_pair (m a c : ℕ) (h : m = a^2+c^2) (hm : m%4=2) :
    a%2=1 ∧ c%2=1 := by
  have t : ∀ i j : Fin 4, (i.val^2+j.val^2)%4=2 → i.val%2=1 ∧ j.val%2=1 := by decide
  have e := t ⟨a%4,by omega⟩ ⟨c%4,by omega⟩ ((residue m a c 4 h).trans hm)
  change (a%4)%2=1 ∧ (c%4)%2=1 at e
  omega

private theorem five (m a c : ℕ) (h : m = a^2+c^2) (hm : m%5=1 ∨ m%5=4) :
    5 ∣ (a:ℤ) ∨ 5 ∣ (c:ℤ) := by
  have t : ∀ i j : Fin 5, (i.val^2+j.val^2)%5=1 ∨ (i.val^2+j.val^2)%5=4 →
      i.val=0 ∨ j.val=0 := by decide
  rw [← residue m a c 5 h] at hm
  have e := t ⟨a%5,by omega⟩ ⟨c%5,by omega⟩ hm
  change a%5=0 ∨ c%5=0 at e
  omega

private theorem seven (m a c : ℕ) (h : m = a^2+c^2)
    (hm : m%7=0 ∨ m%7=3 ∨ m%7=5 ∨ m%7=6) :
    7 ∣ (a:ℤ)+2*c ∨ 7 ∣ (a:ℤ)-2*c ∨ 7 ∣ 2*(a:ℤ)+c ∨ 7 ∣ 2*(a:ℤ)-c := by
  have t : ∀ i j : Fin 7, (i.val^2+j.val^2)%7=0 ∨ (i.val^2+j.val^2)%7=3 ∨
      (i.val^2+j.val^2)%7=5 ∨ (i.val^2+j.val^2)%7=6 →
      7 ∣ (i.val:ℤ)+2*j.val ∨ 7 ∣ (i.val:ℤ)-2*j.val ∨
      7 ∣ 2*(i.val:ℤ)+j.val ∨ 7 ∣ 2*(i.val:ℤ)-j.val := by decide
  rw [← residue m a c 7 h] at hm
  have e := t ⟨a%7,by omega⟩ ⟨c%7,by omega⟩ hm
  change 7 ∣ ((a%7:ℕ):ℤ)+2*((c%7:ℕ):ℤ) ∨ 7 ∣ ((a%7:ℕ):ℤ)-2*((c%7:ℕ):ℤ) ∨
      7 ∣ 2*((a%7:ℕ):ℤ)+((c%7:ℕ):ℤ) ∨ 7 ∣ 2*((a%7:ℕ):ℤ)-((c%7:ℕ):ℤ) at e
  omega

end FourCubesEven
open FourCubesEven

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mse_2751881_R2_H2_R3.H2 := by
  rintro b D M ⟨hm,chart⟩ hf
  obtain ⟨a,c,eq⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  obtain ⟨ha,hc⟩ := odd_pair M a c eq hm
  have e : (M:ℤ) = (a:ℤ)^2+(c:ℤ)^2 := by exact_mod_cast eq
  rcases chart with ⟨rfl,rfl⟩|⟨rfl,rfl,h5⟩|⟨rfl,rfl⟩|⟨rfl,rfl,h7⟩
  · exact ⟨a,c,by omega,by omega,by simpa using e⟩
  · rcases five M a c eq h5 with ⟨z,hz⟩|⟨z,hz⟩
    · refine ⟨c,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz,add_comm,one_mul,e]
    · refine ⟨a,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz,one_mul,e]
  · refine ⟨5*(a:ℤ),c,by omega,by omega,?_⟩
    push_cast
    linear_combination 25*e
  · rcases seven M a c eq h7 with ⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩|⟨z,hz⟩
    · refine ⟨2*(a:ℤ)-c,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz]
      linear_combination 5*e
    · refine ⟨2*(a:ℤ)+c,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz]
      linear_combination 5*e
    · refine ⟨(a:ℤ)-2*c,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz]
      linear_combination 5*e
    · refine ⟨(a:ℤ)+2*c,z,by omega,by omega,?_⟩
      push_cast
      rw [← hz]
      linear_combination 5*e
