import OMAReductions.R_oeis_a401194_R2
import Mathlib

/-!
Use a rational upper bound c/d on h*t/P to certify BOTH tangent
inequalities. The two linear equations are inspired by TangentCover.linear_pair
in PR 288773. Our criterion and the mod-nine covering proof are independent
of that PR. H2 covers the complete interval 15/2 through 45/4 and also
part of the interval from 7 to 15/2. H3 excludes any further certificates.
-/

namespace OMA.R_oeis_a401194_R2_H1_R2
open OMA.S_oeis_a401194

def H1 : Prop :=
  ∀ p q : ℕ, (∃ P Q a b h l t e c d : ℕ, P*Q = p*q ∧ 0 < Q ∧
        0 < b ∧ 0 < h ∧ 0 < t ∧ 0 < e ∧ 0 < d ∧ c ≤ d ∧
        b^2 * (c+d)^2 ≤ (a^2+b^2)*d^2 ∧ d*h*t ≤ c*P ∧
        b^2*e + h*Q = l*P ∧ h*(Q + l*t) = a^2*e) →
    Attained (p*q)

def H2 : Prop :=
  ∀ p q : ℕ, 0 < p → ¬ 3 ∣ p → ¬ 3 ∣ q → ¬ p ∣ q →
    (15*p ≤ 2*q ∨ (7*p < q ∧ (q%9 = (2*p)%9 ∨ q%9 = (4*p)%9 ∨ q%9 = (5*p)%9 ∨ q%9 = (8*p)%9))) →
    4*q ≤ 45*p → ∃ P Q a b h l t e c d : ℕ, P*Q = p*q ∧ 0 < Q ∧
        0 < b ∧ 0 < h ∧ 0 < t ∧ 0 < e ∧ 0 < d ∧ c ≤ d ∧
        b^2 * (c+d)^2 ≤ (a^2+b^2)*d^2 ∧ d*h*t ≤ c*P ∧
        b^2*e + h*Q = l*P ∧ h*(Q + l*t) = a^2*e

def H3 : Prop :=
  ∀ p q : ℕ, 7 < p → p < q → p.Prime → q.Prime → p%8=5 →
    (q%8=5 ∨ q%8=7) → 2*p*q < (q-p)^2 →
    (45*p < 4*q ∨ ¬ (15*p ≤ 2*q ∨ (7*p < q ∧ (q%9 = (2*p)%9 ∨ q%9 = (4*p)%9 ∨ q%9 = (5*p)%9 ∨ q%9 = (8*p)%9)))) →
    ¬ (∃ P Q a b h l t e c d : ℕ, P*Q = p*q ∧ 0 < Q ∧
        0 < b ∧ 0 < h ∧ 0 < t ∧ 0 < e ∧ 0 < d ∧ c ≤ d ∧
        b^2 * (c+d)^2 ≤ (a^2+b^2)*d^2 ∧ d*h*t ≤ c*P ∧
        b^2*e + h*Q = l*P ∧ h*(Q + l*t) = a^2*e) → Attained (p*q)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401194_R2.H1 := by
  intro build cover rest p t hp ht hP hQ h8 h8' gap
  let q := p+2*t
  have hp3 : ¬ 3 ∣ p := by rw [Nat.dvd_prime hP]; omega
  have hq3 : ¬ 3 ∣ q := by rw [Nat.dvd_prime hQ]; omega
  have hpq : ¬ p ∣ q := by rw [Nat.dvd_prime hQ]; omega
  by_contra hm
  have miss := mt (build p q) hm
  apply hm
  apply rest p q hp (by omega) hP hQ h8 h8' _ _ miss
  · rw [show q-p = 2*t by omega]
    unfold q
    nlinarith
  · exact or_iff_not_imp_left.mpr (fun h a =>
      miss (cover p q (by omega) hp3 hq3 hpq a (by omega)))

end OMA.R_oeis_a401194_R2_H1_R2
