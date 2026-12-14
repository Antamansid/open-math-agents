import OMAReductions.R_oeis_a249669_R1_H2_R2
import Mathlib
open Real Finset
namespace GapWindow

lemma log_test (i a b : ℕ) (hi : 0 < i) (ha : 0 < a) (hb : 0 < b) :
    b ≤ ⌊(a:ℝ)^(1+1/(i:ℝ))⌋₊ ↔
      ((i:ℝ)+1)*log ((b:ℝ)/a) ≤ log b := by
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hi' : 0 < (i:ℝ) := by positivity
  rw [Nat.le_floor_iff (by positivity),← Real.log_le_log_iff hb' (by positivity),
    Real.log_rpow ha', log_div hb'.ne' ha'.ne']
  rw [← mul_le_mul_iff_right₀ hi',← mul_assoc,mul_add,mul_one,mul_one_div,div_self hi'.ne']
  constructor <;> intro h <;> linarith

/-- A larger relative gap just before a failure would already be a failure. -/
theorem transfer (i n a b p q : ℕ)
    (hi : 0 < i) (hn : 0 < n) (ha : 0 < a) (hab : a < b) (hbp : b ≤ p) (hpq : p < q)
    (hw : n*p ≤ (i+1)*q)
    (before : b ≤ ⌊(a:ℝ)^(1+1/(i:ℝ))⌋₊)
    (after : ¬ q ≤ ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊) :
    (b-a)*p < (q-p)*b := by
  have hb : 0 < b := by omega
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  rw [log_test i a b hi ha hb] at before
  rw [log_test n p q hn hp hq,not_le] at after
  have hl := log_div hq'.ne' hp'.ne'
  let u := (q:ℝ)/p-1
  have hu : 0 < u := sub_pos.mpr ((one_lt_div hp').mpr (by exact_mod_cast hpq))
  have e : 1+u = (q:ℝ)/p := by unfold u; ring
  by_contra! h
  have h' : ((q:ℝ)-p)*b ≤ ((b:ℝ)-a)*p := by
    have hh : ((q-p:ℕ):ℝ)*b ≤ ((b-a:ℕ):ℝ)*p := by exact_mod_cast h
    rwa [Nat.cast_sub hpq.le,Nat.cast_sub hab.le] at hh
  have hba : (a:ℝ)/b ≤ 1-u := by
    unfold u
    field_simp
    linarith
  have h0 : 0 < 1-u := lt_of_lt_of_le (by positivity) hba
  have h1 : (1+u)*log (1+u) ≤ -log (1-u) := by
    have hu1 : 0 < 1+u := by positivity
    have hprod := log_le_sub_one_of_pos (mul_pos hu1 h0)
    rw [log_mul hu1.ne' h0.ne'] at hprod
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu1) hu.le]
  have h2 : (1+u)*log (1+u) ≤ log ((b:ℝ)/a) := by
    have hx := Real.log_le_log (by positivity) hba
    rw [log_div ha'.ne' hb'.ne'] at hx
    rw [log_div hb'.ne' ha'.ne']
    linarith
  have h3 : (n:ℝ) ≤ (i+1:ℝ)*(1+u) := by
    rw [e,← mul_div_assoc,le_div_iff₀ hp']
    exact_mod_cast hw
  have h4 : log p < (n:ℝ)*log (1+u) := by rw [e]; linarith
  have h5 := mul_le_mul_of_nonneg_right h3 (log_nonneg (show 1 ≤ 1+u by linarith))
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (i:ℝ)+1 by positivity)
  have h7 := Real.log_le_log hb' (show (b:ℝ) ≤ p by exact_mod_cast hbp)
  linarith

end GapWindow

theorem OMA.solution : OMA.R_oeis_a249669_R1_H2_R2.H2 := GapWindow.transfer
