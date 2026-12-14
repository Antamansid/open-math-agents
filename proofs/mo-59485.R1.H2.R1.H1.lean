import OMAReductions.R_mo_59485_R1_H2_R1
import Mathlib
open Real Int Filter
namespace LangOrbit
noncomputable def T (x : ℝ) : ℝ := (Int.fract x)⁻¹
noncomputable def Q (x : ℝ) (r : ℚ) : ℝ := 1/((r.den:ℝ)^2*|x-r|)

lemma irr {x : ℝ} (h : Irrational x) : Irrational (T x) :=
  (h.sub_intCast ⌊x⌋).inv

lemma gt {x : ℝ} (h : Irrational x) : 1 < T x :=
  (one_lt_inv₀ (Int.fract_pos.mpr (h.ne_int _))).mpr (Int.fract_lt_one _)

lemma conv_ge {x : ℝ} (h : Irrational x) (hx : 1 ≤ x) (n : ℕ) :
    (1:ℚ) ≤ x.convergent n := by
  induction n generalizing x with
  | zero =>
    rw [convergent_zero]
    exact_mod_cast (Int.le_floor.mpr (by simpa using hx : ((1:ℤ):ℝ) ≤ x))
  | succ n ih =>
    rw [convergent_succ]
    have h1 := ih (irr h) (gt h).le
    have h2 : (1:ℚ) ≤ ⌊x⌋ :=
      by exact_mod_cast (Int.le_floor.mpr (by simpa using hx : ((1:ℤ):ℝ) ≤ x))
    exact h2.trans (le_add_of_nonneg_right (inv_nonneg.mpr (zero_le_one.trans h1)))

lemma den_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ((x.convergent (n+1)).den:ℝ) =
      (((T x).convergent n).den:ℝ)*((T x).convergent n:ℝ) := by
  let r := (T x).convergent n
  have hr : 1 ≤ r := conv_ge (irr hx) (gt hx).le _
  have hn : 0 < r.num := Rat.num_pos.mpr (by linarith)
  change (((⌊x⌋:ℚ)+r⁻¹).den:ℝ) = (r.den:ℝ)*(r:ℝ)
  rw [Rat.intCast_add_den,Rat.den_inv,if_neg hn.ne']
  have he := congrArg (fun q : ℚ => (q:ℝ)) r.den_mul_eq_num
  push_cast at he
  rw [he]
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hn]

lemma quality_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |Q x (x.convergent (n+1)) - Q (T x) ((T x).convergent n)| ≤ 1 := by
  let s := (T x).convergent n
  have hs : (1:ℝ) ≤ s := by exact_mod_cast conv_ge (irr hx) (gt hx).le n
  have hs0 : (0:ℝ) < s := by linarith
  have hb : 0 < T x := lt_trans zero_lt_one (gt hx)
  have he : T x - s ≠ 0 := sub_ne_zero.mpr ((irr hx).ne_rat s)
  have hd : (1:ℝ) ≤ s.den := by exact_mod_cast (s.den_pos : 1 ≤ s.den)
  have hd0 : (0:ℝ) < s.den := by linarith
  have heq : |x - (x.convergent (n+1):ℝ)| = |T x-s|/(T x*s) := by
    have e : (x.convergent (n+1):ℝ) = ⌊x⌋ + (s:ℝ)⁻¹ := by
      change (((⌊x⌋:ℚ) + s⁻¹:ℚ):ℝ) = _
      push_cast
      rfl
    rw [e,show x - (⌊x⌋+(s:ℝ)⁻¹) = (s-T x)/(T x*s) by
      have hh : x - ⌊x⌋ = (T x)⁻¹ := by unfold T; rw [inv_inv]; rfl
      rw [← sub_sub,hh]
      field_simp]
    rw [abs_div,abs_of_pos (mul_pos hb hs0),abs_sub_comm]
  have ha := abs_pos.mpr he
  unfold Q
  rw [den_step hx,heq]
  change |1/(((s.den:ℝ)*s)^2*(|T x-s|/(T x*s))) - 1/((s.den:ℝ)^2*|T x-s|)| ≤ 1
  have ee : 1/(((s.den:ℝ)*s)^2*(|T x-s|/(T x*s))) - 1/((s.den:ℝ)^2*|T x-s|) =
      (T x-s)/((s.den:ℝ)^2*s*|T x-s|) := by field_simp
  rw [ee,abs_div,abs_of_pos (by positivity : 0 < (s.den:ℝ)^2*s*|T x-s|),div_le_iff₀ (by positivity),one_mul]
  exact le_mul_of_one_le_left ha.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hs)

lemma two_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    2*(((T (T x)).convergent n).den:ℝ) ≤ ((x.convergent (n+2)).den:ℝ) := by
  let s := (T (T x)).convergent n
  have hs : (1:ℝ) ≤ s := by exact_mod_cast conv_ge (irr (irr hx)) (gt (irr hx)).le n
  have hs0 : (0:ℝ) < s := by linarith
  have ha : (1:ℝ) ≤ ⌊T x⌋ := by
    exact_mod_cast (Int.le_floor.mpr (by simpa using (gt hx).le : ((1:ℤ):ℝ) ≤ T x))
  rw [den_step hx,den_step (irr hx)]
  have he : ((T x).convergent (n+1):ℝ) = ⌊T x⌋+(s:ℝ)⁻¹ := by
    change (((⌊T x⌋:ℚ) + s⁻¹:ℚ):ℝ) = _
    push_cast
    rfl
  rw [he,mul_assoc,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change 2 ≤ (s:ℝ)*(⌊T x⌋+(s:ℝ)⁻¹)
  rw [mul_add,mul_inv_cancel₀ hs0.ne']
  linarith [one_le_mul_of_one_le_of_one_le hs ha]

theorem index (x : ℝ) (hx : Irrational x) (n : ℕ) :
    (n:ℝ) ≤ 4*log (x.convergent n).den + 1 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one =>
    have h := log_nonneg (by exact_mod_cast ((x.convergent 1).den_pos :
      1 ≤ (x.convergent 1).den) : (1:ℝ) ≤ (x.convergent 1).den)
    rw [Nat.cast_one]
    linarith
  | more n ih _ =>
    have hd : 0 < (((T (T x)).convergent n).den:ℝ) := by exact_mod_cast Rat.den_pos _
    have hl := Real.log_le_log (by positivity) (two_step hx n)
    rw [Real.log_mul (by norm_num) hd.ne'] at hl
    push_cast
    linarith [ih _ (irr (irr hx)),Real.log_two_gt_d9]

theorem quality (x : ℝ) (hx : Irrational x) (n : ℕ) :
    |Q x (x.convergent n) - T^[n + 1] x| ≤ (n:ℝ) := by
  induction n generalizing x with
  | zero =>
    have he : Q x (x.convergent 0) = T x := by
      unfold Q T
      rw [convergent_zero,Rat.den_intCast]
      push_cast
      rw [Int.self_sub_floor,abs_of_pos (Int.fract_pos.mpr (hx.ne_int _))]
      simp
    rw [he]
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply T (n+1),Nat.cast_succ]
    have h := abs_sub_le (Q x (x.convergent (n+1))) (Q (T x) ((T x).convergent n))
      (T^[n + 1] (T x))
    linarith [quality_step hx n,ih _ (irr hx)]

end LangOrbit

theorem OMA.solution : OMA.R_mo_59485_R1_H2_R1.H1 := fun x hx n => ⟨LangOrbit.index x hx n,LangOrbit.quality x hx n⟩
