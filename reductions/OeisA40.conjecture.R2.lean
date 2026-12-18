import FormalConjectures.OEIS.«40»
import Mathlib

/-! A weak-record test for Ordowski's log-log conjecture.

Using the relaxed prime-counting bounds in Dusart, arXiv:1002.0442,
Theorem 6.9 (6.7), the gap threshold lies in an increasing strip of
width one. The first violation beyond the checkpoint must be a weak
record, including ties. No monotonicity of the exact threshold is assumed.
The gap computation up to 10^20 is external, not an axiom here. -/

namespace OMA.R_OeisA40_conjecture_R2
open OeisA40 Real

theorem inc {m n : ℕ} (hm : 0 < m) (hmn : m < n) : a m < a n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hm.trans hmn).ne'
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i < j by omega)

theorem index {n : ℕ} (hn : 0 < n) : Nat.primeCounting (a n) = n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change Nat.count Nat.Prime (Nat.nth Nat.Prime i + 1) = i+1
  rw [Nat.count_succ_eq_succ_count (Nat.prime_nth_prime i),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

def H1 : Prop :=
  ∀ x y r : ℝ, 10^20 ≤ x → x < y → 0 < r →
    let L := log x
    x * (L^2+L+2) ≤ r * L^3 →
    r * L^3 ≤ x * (L^2+L+5/2) →
    (log (log y) - log (log x) < 1 / r → y-x < L^2-L-1/2) ∧
    (1 / r ≤ log (log y) - log (log x) → L^2-L-3/2 < y-x)

def H2 : Prop :=
  ∀ m : ℕ, 10^20 ≤ m →
    let L := log (m:ℝ)
    (m:ℝ) * (L^2+L+2) ≤ (Nat.primeCounting m:ℝ) * L^3 ∧
    (Nat.primeCounting m:ℝ) * L^3 ≤ (m:ℝ) * (L^2+L+5/2)

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → a n < 10^20 →
    log (log (a (n + 1) : ℝ)) - log (log (a n : ℝ)) < 1 / (n:ℝ)

def H4 : Prop :=
  ∀ n : ℕ, 0 < n → 10^20 ≤ a n →
    (∀ m : ℕ, 0 < m → m < n → 10^20 ≤ a m →
      a (m+1) - a m ≤ a (n+1) - a n) →
    (log (a n:ℝ))^2 - log (a n:ℝ) - 3/2 < (a (n+1):ℝ) - a n →
    log (log (a (n + 1) : ℝ)) - log (log (a n : ℝ)) < 1 / (n:ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA40.conjecture := by
  intro strip piEst checkpoint records
  have limits (n : ℕ) (hn : 0 < n) (hx : 10^20 ≤ a n) := by
    have e := piEst _ hx
    dsimp only at e
    rw [index hn] at e
    exact strip (a n) (a (n+1)) n (by exact_mod_cast hx)
      (by exact_mod_cast inc hn (Nat.lt_succ_self n)) (by positivity) e.1 e.2
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : a n < 10^20
    · exact checkpoint n hn small
    have high := le_of_not_gt small
    by_contra! fail
    have lo := (limits n hn high).2 fail
    refine (not_lt.mpr fail) (records n hn high ?_ lo)
    intro m hm lt big
    have hi := (limits m hm big).1 (ih m lt hm)
    have xm : (2:ℝ)^2 ≤ a m := by exact_mod_cast (show 2^2 ≤ a m by omega)
    have l := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) xm
    rw [Real.log_pow] at l
    norm_num at l
    have mon := Real.log_le_log (by linarith : (0:ℝ) < a m)
      (by exact_mod_cast (inc hm lt).le : (a m:ℝ) ≤ a n)
    have lp : 0 ≤ log (a m:ℝ) + log (a n:ℝ) - 1 := by linarith [Real.log_two_gt_d9]
    have close : (a (m+1):ℝ) - a m < ((a (n+1):ℝ) - a n)+1 := by
      nlinarith only [lo,hi,mul_nonneg (sub_nonneg.mpr mon) lp]
    have nat : a (m+1) + a n < a (n+1) + a m + 1 := by
      exact_mod_cast (show (a (m+1):ℝ) + a n < (a (n+1):ℝ) + a m + 1 by linarith)
    omega

end OMA.R_OeisA40_conjecture_R2
