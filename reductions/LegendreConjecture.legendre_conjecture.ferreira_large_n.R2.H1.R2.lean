import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2
import Mathlib

/-! A one-sided fourth moment averaged jointly over all starting positions
and a range of lengths. Only powers of two are needed as scales. -/
namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R2
open Filter Finset ArithmeticFunction

/-- Finite exception count on each scale. -/
def H1 : Prop :=
  ∀ j : ℕ, 10 ≤ j →
    let H : ℕ := 2^j
    ∀ s : Finset ℕ, (∀ n ∈ s, 2*H ≤ n ∧ n < 4*H) →
      (∀ n ∈ s, (∑ m ∈ Ioo (n^2) ((n+1)^2), vonMangoldt m) ≤
        (Nat.log 2 ((n+1)^2) : ℝ) * Real.log (((n+1)^2 : ℕ) : ℝ)) →
      (s.card:ℝ) * ((H:ℝ)^6/8) ≤
      ∑ x ∈ Ico (4*H^2) (16*H^2), ∑ h ∈ Ico H (2*H),
      (max 0 ((h:ℝ) - ∑ m ∈ Ioc x (x+h), vonMangoldt m))^4

/-- A dyadic short-interval moment estimate with no square endpoints in the summands. -/
def H2 : Prop :=
  ∀ᶠ j : ℕ in atTop,
    let H : ℕ := 2^j
    (∑ x ∈ Ico (4*H^2) (16*H^2), ∑ h ∈ Ico H (2*H),
      (max 0 ((h:ℝ) - ∑ m ∈ Ioc x (x+h), vonMangoldt m))^4) < (H:ℝ)^6/8

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2.H1 := by
  intro count average
  obtain ⟨k,hk⟩ := eventually_atTop.mp average
  filter_upwards [eventually_ge_atTop (2^(max k 10 + 1) : ℕ)] with n hn
  have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  let j := Nat.log 2 n - 1
  have hj : 10 ≤ j := by unfold j; omega
  have jk : k ≤ j := by unfold j; omega
  have e : Nat.log 2 n = j+1 := by unfold j; omega
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have l := Nat.pow_log_le_self 2 pos.ne'
  have r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [e,pow_succ] at l
  rw [e,pow_succ,pow_succ] at r
  by_contra! bad
  have lower := count j hj {n} (by
    intro m hm
    obtain rfl := mem_singleton.mp hm
    constructor <;> omega) (by simpa using bad)
  simp only [card_singleton,Nat.cast_one,one_mul] at lower
  exact (hk j jk).not_ge lower

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R2
