import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2

/-! A sharper slope window for integral parity words. Two integer
power comparisons put the ratio strictly between Farey neighbors,
without numerical logarithms or any unverified convergence assumption. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2

open Finset

/-- Strengthen the slope bound by realizing the parity word and
excluding small inputs from periodic orbits. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 0 < k →
    2^k*n = 3^S.card*n + ∑ i ∈ S, 2^i*3^(S.filter fun j => i < j).card →
    2^k*393220^S.card ≤ 1179661^S.card

/-- The remaining words have at least 1636 odd positions. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 1636 ≤ S.card →
    3^S.card < 2^k → 2^k*393220^S.card ≤ 1179661^S.card →
    2^k*n ≠ 3^S.card*n + ∑ i ∈ S, 2^i*3^(S.filter fun j => i < j).card

theorem lower_side {k s : ℕ} (h : 3^s < 2^k) : 1054*s < 665*k := by
  have cmp : (2:ℕ)^1054 ≤ 3^665 := by decide +kernel
  have e : (2:ℕ)^(1054*s) < 2^(665*k) := by
    rw [pow_mul,mul_comm 665 k,pow_mul]
    apply (Nat.pow_le_pow_left cmp s).trans_lt
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left h (by decide)
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp e

theorem upper_side {k s : ℕ} (hs : 0 < s) (h : 2^k*393220^s ≤ 1179661^s) :
    971*k < 1539*s := by
  have cmp : (1179661:ℕ)^971 < 2^1539*393220^971 := by decide +kernel
  have e := (Nat.pow_le_pow_left h 971).trans_lt
    (show ((1179661:ℕ)^s)^971 < (2^1539*393220^971)^s by
      rw [← pow_mul,mul_comm s,pow_mul]
      exact Nat.pow_lt_pow_left cmp hs.ne')
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm s 971,mul_comm k 971] at e
  have p := Nat.lt_of_mul_lt_mul_right e
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp p

theorem denominator {k s : ℕ} (h : 3^s < 2^k) (hs : 0 < s)
    (hu : 2^k*393220^s ≤ 1179661^s) : 1636 ≤ s := by
  have lo := lower_side h
  have hi := upper_side hs hu
  omega

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H2 := by
  intro slope large k n S hn hsub hcount hl _ eq
  have hk : 0 < k := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  have hu := slope k n S hn hsub hk eq
  exact large k n S hn hsub (denominator hl (by omega) hu) hl hu eq

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2
