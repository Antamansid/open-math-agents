import OMAReductions.R_oeis_a268112_R1
import Mathlib

/-!
Two equal extreme base-p digits are impossible at the end of a least
counterexample. Moreover, such endings inside a proper prefix force
a stronger cap on its numerator valuation.
-/

namespace OMA.R_oeis_a268112_R1_H2_R2

open OMA.S_oeis_a268112

def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 3 ≤ p → (p^2 ∣ k ∨ p^2 ∣ k+1) →
    ((p:ℤ)^3 ∣ (H k).num ↔ (p:ℤ)^4 ∣ (H (k/p)).num)

def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 7 ≤ p → 1 ≤ k → ¬ p^2 ∣ k → ¬ p^2 ∣ k+1 →
    (∀ j : ℕ, 1 ≤ j → 1 ≤ k / p ^ j →
      (p:ℤ) ∣ (H (k / p ^ j)).num ∧
      ¬ (p:ℤ)^4 ∣ (H (k / p ^ j)).num ∧
      (p^2 ∣ k / p ^ j ∨ p^2 ∣ k / p ^ j + 1 →
        ¬ (p:ℤ)^3 ∣ (H (k / p ^ j)).num)) →
    ¬ (p:ℤ)^4 ∣ (H k).num

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1.H2 := by
  intro step rest p k hp h7
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk chain
    have short (j : ℕ) (hj : 1 ≤ j) (hpos : 1 ≤ k / p ^ j) :
        ¬ (p:ℤ)^4 ∣ (H (k / p ^ j)).num := by
      have hpow : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      apply ih _ (Nat.div_lt_self hk hpow) hpos
      intro i hi h
      rw [Nat.div_div_eq_div_mul, ← pow_add] at h ⊢
      exact chain (j+i) (by omega) h
    have endpoint (j : ℕ) (hpos : 1 ≤ k / p ^ j)
        (he : p^2 ∣ k / p ^ j ∨ p^2 ∣ k / p ^ j + 1) :
        ¬ (p:ℤ)^3 ∣ (H (k / p ^ j)).num := by
      intro hc
      have hlarge : p ≤ k / p ^ j := by
        have hsq : p^2 ≤ k / p ^ j + 1 := he.elim
          (fun h => (Nat.le_of_dvd hpos h).trans (Nat.le_succ _))
          (Nat.le_of_dvd (by omega))
        nlinarith
      have h' := (step p _ hp (by omega) he).mp hc
      have hm := Nat.div_pos hlarge hp.pos
      rw [Nat.div_div_eq_div_mul,← pow_succ] at h' hm
      exact short (j+1) (by omega) hm h'
    by_cases he : p^2 ∣ k ∨ p^2 ∣ k+1
    · have hnot : ¬ (p:ℤ)^3 ∣ (H k).num := by simpa using endpoint 0 (by simpa) (by simpa)
      exact fun hc => hnot ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans hc)
    exact rest p k hp h7 hk (fun h => he (.inl h)) (fun h => he (.inr h))
      (fun j hj h => ⟨chain j hj h,short j hj h,endpoint j h⟩)

end OMA.R_oeis_a268112_R1_H2_R2
