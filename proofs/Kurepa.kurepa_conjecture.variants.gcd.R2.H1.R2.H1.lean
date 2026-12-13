import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2
import Mathlib

/-! Binary splitting for left factorials, retaining only the product
and the sum of prefix products in each interval. -/
namespace KurepaBlocks
open Kurepa

def pair (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n+1, 1)
  | k+1 =>
    let v := pair n k
    let w := pair (n+2^k) k
    (v.1*w.1, v.2+v.1*w.2)

theorem split (n k : ℕ) :
    (n+2^k).factorial = n.factorial * (pair n k).1 ∧
    left_factorial (n+2^k) = left_factorial n + n.factorial * (pair n k).2 := by
  induction k generalizing n with
  | zero =>
    simp [pair,Nat.factorial_succ,left_factorial,Finset.sum_range_succ,mul_comm]
  | succ k ih =>
    obtain ⟨prod,sum⟩ := ih n
    obtain ⟨prod',sum'⟩ := ih (n+2^k)
    rw [pow_succ, Nat.mul_two, ← add_assoc,prod',sum',prod,sum,pair]
    constructor <;> ring

def check (k : ℕ) : ℕ :=
  (pair 0 k).2.gcd (pair 0 k).1

theorem certificate (k : ℕ) :
    (left_factorial (2^k)).gcd ((2^k : ℕ).factorial) = check k := by
  obtain ⟨a,b⟩ := split 0 k
  simp only [zero_add,Nat.factorial_zero,one_mul,show left_factorial 0=0 by rfl] at a b
  rw [b,a,check]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem million : (left_factorial (2^20)).gcd ((2^20 : ℕ).factorial) = 2 := by
  rw [certificate]
  decide +kernel

end KurepaBlocks

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2.H1 := by
  exact KurepaBlocks.million

