import FormalConjectures.OEIS.«38098»
import Mathlib

/-!
A short-interval route to Sun's prime density conjecture, without an RH premise.
H1 is checked separately by a segmented odd sieve. H2 is the lower bound of
Dusart (1998 thesis, PDF p. 37). H3 is the remaining explicit upper bound on
prime increments. Its uniform range is stronger than what is needed on powers.
-/
namespace OMA.R_OeisA38098_conjecture1_R2

def H1 : Prop := ∀ k n : ℕ, 2 < k → 2 ≤ n → (n+1)^k ≤ 10000000 →
    (Nat.primeCounting ((n + 1) ^ k) : ℚ) / ((n + 1) ^ k : ℚ) <
    (Nat.primeCounting (n ^ k) : ℚ) / (n ^ k : ℚ)

def H2 : Prop := ∀ x : ℕ, 6000 ≤ x →
    (x : ℝ) < x.primeCounting * (Real.log x - 1)

def H3 : Prop := ∀ x y : ℕ, 6000 ≤ x → 10000000 < y → x < y →
    27*x^2 ≤ (y-x)^3 →
    ((y.primeCounting : ℝ) - x.primeCounting) * (Real.log x - 1) ≤ (y:ℝ) - x

private theorem scale {n k : ℕ} (hn : 2 ≤ n) (hk : 2 < k) :
    27*(n^k)^2 ≤ ((n+1)^k-n^k)^3 ∧ ((n+1)^k)^3 ≤ (n^k)^5 := by
  constructor
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k from hk)
    have h : 3*n^2*n^t ≤ (n+1)^(3+t)-n^(3+t) := by
      rw [pow_add,pow_add]
      have g := Nat.mul_le_mul_left ((n+1)^3) (Nat.pow_le_pow_left (Nat.le_succ n) t)
      apply Nat.le_sub_of_add_le
      exact le_trans (by rw [←add_mul];gcongr; nlinarith) g
    apply le_trans _ (Nat.pow_le_pow_left h 3)
    rw [pow_add,mul_pow, mul_pow, mul_pow]
    have w : (n^t)^2 ≤ (n^t)^3 := Nat.pow_le_pow_right (by positivity) (by decide)
    nlinarith only [Nat.mul_le_mul_left (27*n^6) w]
  · rw [←pow_mul,←pow_mul,mul_comm k 3,mul_comm k 5,pow_mul,pow_mul]
    apply Nat.pow_le_pow_left
    have e : (n+1)^3 * 8 ≤ (3*n)^3 := by
      rw [show (8:ℕ) = 2^3 by decide, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have f := Nat.mul_le_mul_left (n^3) (show 4 ≤ n^2 by nlinarith)
    nlinarith

theorem main : H1 → H2 → H3 → type_of% @OeisA38098.conjecture1 := by
  intro small lower upper k hk n hn
  by_cases h : (n+1)^k ≤ 10000000
  · exact small k n hk hn h
  obtain ⟨gap,ratio⟩ := scale hn hk
  let x := n^k
  let y := (n+1)^k
  have large : 6000 ≤ x := by
    by_contra! hsmall
    have hy := Nat.pow_le_pow_left (show 10000000 ≤ y by unfold y;omega) 3
    have hx := Nat.pow_le_pow_left (show n^k ≤ 6000 by omega) 5
    have bad : (10000000:ℕ)^3 ≤ 6000^5 := hy.trans (ratio.trans hx)
    norm_num at bad
  have lt : x < y := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
  have hlo := lower x large
  have hhi := upper x y (by omega) (by unfold y;omega) lt gap
  have full : (y.primeCounting:ℝ)*x < (x.primeCounting:ℝ)*y := by
    have hy : 0 < (y:ℝ) - x := sub_pos.mpr (by exact_mod_cast lt)
    have hlog : 0 < Real.log x - 1 := by
      by_contra! hz
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x.primeCounting:ℝ) by positivity) hz
      linarith [show 0 ≤ (x:ℝ) by positivity]
    apply lt_of_mul_lt_mul_right _ hlog.le
    have q := mul_lt_mul_of_pos_right hlo hy
    have g := mul_le_mul_of_nonneg_right hhi (show 0 ≤ (x:ℝ) by positivity)
    linarith only [q,g]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold x y at full
  exact_mod_cast full

end OMA.R_OeisA38098_conjecture1_R2
