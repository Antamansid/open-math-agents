import OMAReductions.R_oeis_a401194_R2_H1_R2
import Mathlib
/-!
A finite rational cover for all six possible quotient residues modulo nine.
Use the unswapped orientation on [15/2,9), the swapped one on (10,45/4],
and handle (9,10) by the residue. Four middle charts also reach down to 7.
-/
namespace TangentBand

theorem cover :
  ∀ p q : ℕ, 0 < p → ¬ 3 ∣ p → ¬ 3 ∣ q → ¬ p ∣ q →
    (15*p ≤ 2*q ∨ (7*p < q ∧ (q%9 = (2*p)%9 ∨ q%9 = (4*p)%9 ∨ q%9 = (5*p)%9 ∨ q%9 = (8*p)%9))) →
    4*q ≤ 45*p → ∃ P Q a b h l t e c d : ℕ, P*Q = p*q ∧ 0 < Q ∧
        0 < b ∧ 0 < h ∧ 0 < t ∧ 0 < e ∧ 0 < d ∧ c ≤ d ∧
        b^2 * (c+d)^2 ≤ (a^2+b^2)*d^2 ∧ d*h*t ≤ c*P ∧
        b^2*e + h*Q = l*P ∧ h*(Q + l*t) = a^2*e := by
  intro p q hp hp3 hq3 hn h hu
  have ne (k : ℕ) : q ≠ k*p := fun e => hn ⟨k,e.trans (mul_comm _ _)⟩
  have ne8 := ne 8
  have ne9 := ne 9
  have ne10 := ne 10
  have h7 : 7*p < q := by omega
  by_cases a : 10*p ≤ q
  · refine ⟨q,p,3,1,9,1,(1*q-10*p)/1,(1*q-9*p)/1,1,1,
      mul_comm _ _, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  by_cases b : 15*p ≤ 2*q ∧ q < 9*p
  · by_cases h8 : q < 8*p
    · refine ⟨p,q,4,1,2,17,(8*p-1*q)/1,(17*p-2*q)/1,1,1,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
    · refine ⟨p,q,3,1,1,10,(9*p-1*q)/1,(10*p-1*q)/1,1,1,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  have residues : q%9 = p%9 ∨ q%9 = (2*p)%9 ∨ q%9 = (4*p)%9 ∨
      q%9 = (5*p)%9 ∨ q%9 = (7*p)%9 ∨ q%9 = (8*p)%9 := by
    have H : ∀ i j : Fin 9, ¬ 3 ∣ i.val → ¬ 3 ∣ j.val →
        j.val = i.val ∨ j.val = (2*i.val)%9 ∨ j.val = (4*i.val)%9 ∨
        j.val = (5*i.val)%9 ∨ j.val = (7*i.val)%9 ∨ j.val = (8*i.val)%9 := by decide
    have H' := H ⟨p%9,by omega⟩ ⟨q%9,by omega⟩
      (mt (Nat.dvd_mod_iff (by decide : 3 ∣ 9)).mp hp3)
      (mt (Nat.dvd_mod_iff (by decide : 3 ∣ 9)).mp hq3)
    simpa only [Nat.mul_mod_mod] using H'
  have one7 (hj : q%9 = p%9 ∨ q%9 = (7*p)%9) : 9*p < q := by
    have hunit : p%9 = 1 ∨ p%9 = 2 ∨ p%9 = 4 ∨ p%9 = 5 ∨ p%9 = 7 ∨ p%9 = 8 := by
      have hh := mt (Nat.dvd_mod_iff (by decide : 3 ∣ 9)).mp hp3
      omega
    by_contra! hle
    have he : 2*q < 15*p := by omega
    rcases h with ha|⟨_,ha⟩
    · omega
    · simp only [← Nat.mul_mod_mod _ p 9] at ha hj
      rcases hunit with hh|hh|hh|hh|hh|hh <;> rw [hh] at ha hj <;> norm_num at ha hj <;> omega
  have h89 : q < 8*p ∨ 9*p < q := by omega
  clear h b
  rcases residues with j|j|j|j|j|j
  · have h9 := one7 (Or.inl j)
    by_cases h92 : 5*q ≤ 46*p
    · refine ⟨p,q,11,3,1,10,(121*p-13*q)/9,(10*p-1*q)/9,1,1,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
    · refine ⟨p,q,10,3,10,109,(10*p-1*q)/9,(109*p-10*q)/9,1,1,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  · refine ⟨q,p,2,3,2,1,(2*q-13*p)/9,(1*q-2*p)/9,1,5,
      mul_comm _ _, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  · refine ⟨q,p,4,3,4,1,(4*q-25*p)/9,(1*q-4*p)/9,2,3,
      mul_comm _ _, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  · refine ⟨q,p,5,3,5,1,(5*q-34*p)/9,(1*q-5*p)/9,8,9,
      mul_comm _ _, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  · have h9 := one7 (Or.inr j)
    refine ⟨q,p,7,3,7,1,(7*q-58*p)/9,(1*q-7*p)/9,1,1,
      mul_comm _ _, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
  · by_cases h8 : q < 8*p
    · refine ⟨p,q,4,3,2,25,(8*p-1*q)/9,(25*p-2*q)/9,2,3,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega
    · have h9 : 9*p < q := by omega
      refine ⟨p,q,5,3,1,17,(25*p-2*q)/9,(17*p-1*q)/9,8,9,
        rfl, by omega, by decide, by decide, ?_, ?_, by decide, by decide,
        by decide, ?_, ?_, ?_⟩ <;> norm_num <;> omega

end TangentBand

theorem OMA.solution : OMA.R_oeis_a401194_R2_H1_R2.H2 := TangentBand.cover
