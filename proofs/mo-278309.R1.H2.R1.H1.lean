import OMAReductions.R_mo_278309_R1_H2_R1

import Mathlib

/-! Estimates for sums of two squares on a short diagonal box. -/
namespace DiagonalBox
open Finset
theorem unique : ∀ n h : ℕ, 0 < n → h^2 ≤ n →
    ∀ a b c d : ℕ, n ≤ a → a ≤ b → b ≤ n+h → n ≤ c → c ≤ d → d ≤ n+h →
    a^2+b^2 = c^2+d^2 → a = c ∧ b = d := by
  intro n h hn hs a b c d A B C D E F eq
  have bound (u v : ℕ) (lo : n ≤ u) (mid : u ≤ v) (hi : v ≤ n+h) :
      2*(u^2+v^2) ≤ (u+v)^2+n := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le mid
    have H := Nat.pow_le_pow_left (show w ≤ h by omega) 2
    nlinarith
  have step (s t : ℕ) (le : 2*n ≤ s) (lt : s < t) : s^2+n < t^2 := by
    nlinarith [Nat.pow_le_pow_left (show s+1 ≤ t by omega) 2]
  have low (u v : ℕ) : (u+v)^2 ≤ 2*(u^2+v^2) := by
    exact_mod_cast (show ((u:ℤ)+v)^2 ≤ 2*(u^2+(v:ℤ)^2) by nlinarith [sq_nonneg ((u:ℤ)-v)])
  have sums : a+b = c+d := by
    rcases lt_trichotomy (a+b) (c+d) with lt|s|gt
    · have := step _ _ (by omega : 2*n ≤ a+b) lt
      have := bound a b A B C
      have := low c d
      omega
    · exact s
    have := step _ _ (by omega : 2*n ≤ c+d) gt
    have := bound c d D E F
    have := low a b
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le B
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le E
  subst b d
  have z : u^2 = v^2 := by nlinarith [congrArg (fun x : ℕ => x^2) sums]
  have : u = v := by nlinarith
  omega

end DiagonalBox

theorem OMA.solution : OMA.R_mo_278309_R1_H2_R1.H1 := DiagonalBox.unique
