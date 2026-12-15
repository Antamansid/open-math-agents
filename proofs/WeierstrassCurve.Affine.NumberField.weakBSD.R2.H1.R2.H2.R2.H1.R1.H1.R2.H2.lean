import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2

import Mathlib

/-! Reconstruction from normalized Hecke relations, including bad primes. -/
namespace MatchHecke
open scoped Classical
theorem reconstruct : ∀ (a b d : ℕ → ℂ), a 1 = b 1 →
    (∀ p : ℕ, p.Prime → a p = b p) →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) = a p * a n - d p * (if p ∣ n then a (n/p) else 0)) →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      b (p*n) = b p * b n - d p * (if p ∣ n then b (n/p) else 0)) →
    ∀ n : ℕ, 0 < n → a n = b n := by
  intro a b d one primes A B n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos
    by_cases hn : n = 1
    · rwa [hn]
    obtain ⟨p,hp,m,eq⟩ := Nat.exists_prime_and_dvd hn
    subst n
    have mp : 0 < m := Nat.pos_of_mul_pos_left pos
    have lt : m < p*m := by nlinarith [hp.two_le]
    rw [A p hp m mp,B p hp m mp,primes p hp,ih m lt mp]
    split
    next dvd =>
      have lo := Nat.div_pos (Nat.le_of_dvd mp dvd) hp.pos
      rw [ih _ ((Nat.div_le_self _ _).trans_lt lt) lo]
    rfl

end MatchHecke

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2.H2 := MatchHecke.reconstruct
