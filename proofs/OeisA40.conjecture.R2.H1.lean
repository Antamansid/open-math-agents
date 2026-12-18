import OMAReductions.R_OeisA40_conjecture_R2
import Mathlib
/-! Width-one bounds for the transition in the log-log gap test. -/
namespace OrdowskiBand
open Real

theorem bounds (x y r : ℝ) (hx : 10^20 ≤ x) (hxy : x < y) (hr : 0 < r)
    (low : x * (log x ^ 2 + log x + 2) ≤ r * log x ^ 3)
    (high : r * log x ^ 3 ≤ x * (log x ^ 2 + log x + 5/2)) :
    (log (log y) - log (log x) < 1 / r → y-x < log x ^ 2-log x-1/2) ∧
    (1 / r ≤ log (log y) - log (log x) → log x ^ 2-log x-3/2 < y-x) := by
  let L := log x
  let M := log y
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have hL : 40 ≤ L := by
    have e := log_le_log (show (0:ℝ) < 2^60 by norm_num) (show (2:ℝ)^60 ≤ x by linarith)
    rw [log_pow] at e
    norm_num at e
    unfold L
    linarith [log_two_gt_d9]
  have lp : 0 < L := by linarith
  have mp : 0 < M := lt_trans lp (Real.log_lt_log xpos hxy)
  have size : 4*(1+L)*L^3 ≤ x := by
    have g := Real.pow_div_factorial_le_exp L lp.le 7
    have ex : exp L = x := Real.exp_log xpos
    rw [ex] at g
    norm_num [Nat.factorial] at g
    have c : 4*(1+L)*5040 ≤ L^4 := by
      have c1 : (40:ℝ)^3 ≤ L^3 := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_right c1 lp.le,hL]
    linarith only [mul_le_mul_of_nonneg_right c (show 0 ≤ L^3 by positivity),g]
  have sandwich (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      b-a ≤ b*(log b-log a) ∧ a*(log b-log a) ≤ b-a := by
    have e := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    have f := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne',inv_div] at e
    rw [Real.log_div hb.ne' ha.ne'] at f
    constructor
    · field_simp at e
      linarith
    · field_simp at f
      linarith
  have xy : y-x ≤ y*(M-L) ∧ x*(M-L) ≤ y-x := sandwich x y xpos ypos
  have lm := sandwich L M lp mp
  change x * (L^2+L+2) ≤ r*L^3 at low
  change r * L^3 ≤ x*(L^2+L+5/2) at high
  have rlow : x * (L^2+L+7/4) ≤ (r-1-L)*L^3 := by linarith
  have ra : 0 < r-1-L := by
    have z : 0 < (r-1-L)*L^3 := lt_of_lt_of_le (by positivity) rlow
    exact pos_of_mul_pos_left z (by positivity)
  have hi : x*L ≤ (r-1-L)*(L^2-L-1/2) := by
    have b : L^2*1/4 - (9/4)*L - 7/8 ≥ 0 := by nlinarith
    have c : 0 ≤ L^2-L-1/2 := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right rlow c, mul_nonneg xpos.le b]
  have lo : r*(L^2-L-3/2) < x*L := by
    have b : 0 ≤ L^2-L-3/2 := by nlinarith
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right high b,
      show 0 < x * (4*L+15/4) by positivity]
  constructor
  · intro pass
    change log M-log L < 1/r at pass
    have g : (r-1)*(M-L) < L := by
      linarith only [mul_le_mul_of_nonneg_left lm.1 hr.le,
        mul_lt_mul_of_pos_left ((lt_div_iff₀ hr).mp pass) mp]
    have z : (r-1-L)*(y-x) < x*L := by
      linarith only [mul_le_mul_of_nonneg_left xy.1 (by linarith : 0 ≤ r-1),
        mul_lt_mul_of_pos_left g ypos]
    exact lt_of_mul_lt_mul_left (z.trans_le hi) ra.le
  · intro fail
    change 1/r ≤ log M-log L at fail
    have g : L ≤ r*(M-L) := by
      linarith only [mul_le_mul_of_nonneg_left lm.2 hr.le,
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp fail) lp.le]
    have z : x*L ≤ r*(y-x) := by
      linarith only [mul_le_mul_of_nonneg_left g xpos.le,
        mul_le_mul_of_nonneg_left xy.2 hr.le]
    exact lt_of_mul_lt_mul_left (lo.trans_le z) hr.le

end OrdowskiBand

theorem OMA.solution : OMA.R_OeisA40_conjecture_R2.H1 := OrdowskiBand.bounds
