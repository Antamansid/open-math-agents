import OMAReductions.R_oeis_a205510_R1_H1_R1
import Mathlib

namespace TwinPeriod

lemma logGrowth (j : ℕ) (hj : 20 ≤ j) :
    112 * (4+6*(j+1)) < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

theorem scale (t : ℕ) (ht : 2^20 ≤ t) :
    14*t^2*(2*(Nat.sqrt (8*t^6+3)+1)*(Nat.log 2 (8*t^6+3)+1)) < t^6 := by
  let j := Nat.log 2 t
  have ht0 : 0 < t := by omega
  have h1 := Nat.pow_log_le_self 2 ht0.ne'
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  have hj : 20 ≤ j := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_lt h2)
    unfold j
    omega
  have hu : 8*t^6+3 < 2^(4+6*(j+1)) := by
    rw [pow_add,mul_comm 6, pow_mul]
    have := Nat.pow_lt_pow_left (show t < 2^(j+1) from h2) (by decide : 6 ≠ 0)
    norm_num
    omega
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (show 8*t^6+3 ≠ 0 by omega)).trans_lt hu)
  have hs : Nat.sqrt (8*t^6+3)+1 ≤ 4*t^3 := by
    have h := Nat.sqrt_le (8*t^6+3)
    by_contra! hgt
    have hsq := Nat.pow_le_pow_left (by omega : 4*t^3 ≤ Nat.sqrt (8*t^6+3)) 2
    nlinarith [show 1 ≤ t^6 by exact Nat.one_le_pow _ t (by omega)]
  calc
    _ ≤ 14*t^2*(2*(4*t^3)*(4+6*(j+1))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hlog)
    _ = t^5*(112*(4+6*(j+1))) := by ring
    _ < t^5*t := Nat.mul_lt_mul_of_pos_left ((logGrowth j hj).trans_le h1) (by positivity)
    _ = _ := by ring

end TwinPeriod

theorem OMA.solution : OMA.R_oeis_a205510_R1_H1_R1.H3 := TwinPeriod.scale

