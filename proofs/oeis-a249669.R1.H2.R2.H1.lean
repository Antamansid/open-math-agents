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

theorem integer_test (i a b : ℕ) (hi : 0 < i) (ha : 0 < a) (hb : 0 < b) :
    b ≤ ⌊(a:ℝ)^(1+1/(i:ℝ))⌋₊ ↔ b^i ≤ a^(i+1) := by
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  rw [log_test i a b hi ha hb, log_div hb'.ne' ha'.ne']
  have e : b^i ≤ a^(i+1) ↔ (b:ℝ)^i ≤ (a:ℝ)^(i+1) := by norm_cast
  rw [e,← Real.log_le_log_iff (by positivity : 0 < (b:ℝ)^i) (by positivity : 0 < (a:ℝ)^(i+1)),log_pow,log_pow]
  push_cast
  constructor <;> intro h <;> linarith

theorem size (n p q : ℕ) (hn : 0 < n) (hp : 0 < p) (hpq : p < q)
    (h : ¬ q ≤ ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊) :
    (p:ℝ)*log p < n*((q:ℝ)-p) := by
  have hq : 0 < q := hp.trans hpq
  have hp' : 0 < (p:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  rw [log_test n p q hn hp hq,not_le,log_div hq'.ne' hp'.ne'] at h
  have hu := log_le_sub_one_of_pos (show 0 < (q:ℝ)/p by positivity)
  rw [log_div hq'.ne' hp'.ne'] at hu
  have e : log p < n*((q:ℝ)/p-1) := by
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]
  have he := mul_lt_mul_of_pos_left e hp'
  ring_nf at he
  field_simp at he
  linarith


end GapWindow

theorem OMA.solution : OMA.R_oeis_a249669_R1_H2_R2.H1 := by
  intro n p q hn hp hpq h
  exact ⟨lt_of_not_ge (fun e => h ((GapWindow.integer_test n p q hn hp (hp.trans hpq)).mpr e)),
    GapWindow.size n p q hn hp hpq h⟩
