import OMAReductions.R_oeis_a275648_R1
import Mathlib

/-!
H1 covers 2112 small pairs. H2 converts a near-diagonal slice into
an ordered multiplier-two representation, without prescribing the
odd coordinate. H3 asks for an Eisenstein norm (3m-s²)/2 in a short
interval, where m = 4^j*d-3 and 14m/5 ≤ s² ≤ 3m.
-/
namespace OMA.R_oeis_a275648_R1_H3_R1

def H1 : Prop := ∀ j d : ℕ, 0 < j → j ≤ 64 → d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ) →
  let n := 1 + 4^j*d
  n ≠ 77 → (¬ ∃ r s : ℕ, 0 < r ∧ r < s ∧ r^2+s^2=n) →
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(1+y^2+z^2)+w^2 = n

def H2 : Prop := ∀ m s u v : ℕ, m % 4 = 1 →
    s^2 + 2*(u^2 + u*v + v^2) = 3*m → 28*(u^2 + u*v + v^2) ≤ s^2 →
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(y^2+z^2)+w^2 = m

def H3 : Prop := ∀ j d : ℕ, 64 < j → d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ) →
    ∃ s u v : ℕ, s^2 + 2*(u^2 + u*v + v^2) + 9 = 3*4^j*d ∧
      28*(u^2 + u*v + v^2) ≤ s^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275648_R1.H3 := by
  intro small sector tail j d hj hd
  by_cases h : j ≤ 64
  · exact small j d hj h hd
  obtain ⟨s,u,v,he,hb⟩ := tail j d (by omega) hd
  have div : 4 ∣ 4^j*d := dvd_mul_of_dvd_left (dvd_pow_self 4 hj.ne') _
  have low : 3 ≤ 4^j*d := by
    rw [mul_assoc 3] at he
    omega
  rw [mul_assoc 3] at he
  obtain ⟨y,z,w,hy,hz,hw⟩ := sector (4^j*d-3) s u v (by omega) (by omega) hb
  intro n _ _
  exact ⟨y,z,w,hy,hz,by dsimp [n]; omega⟩

end OMA.R_oeis_a275648_R1_H3_R1
