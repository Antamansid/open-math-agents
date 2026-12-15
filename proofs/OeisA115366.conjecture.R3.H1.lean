import OMAReductions.R_OeisA115366_conjecture_R3

import Mathlib

/-! Certified bounds for the accelerated discriminant-five factors. -/
namespace FiveFactors
open Filter Finset
open scoped Topology
theorem enclosed (g u : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (lo : a ≤ g N) (hi : u N ≤ b)
    (step : ∀ n : ℕ, N ≤ n → g n ≤ g (n+1) ∧ u (n+1) ≤ u n ∧ g n ≤ u n) :
    ∃ c : ℝ, Tendsto g atTop (𝓝 c) ∧ a ≤ c ∧ c ≤ b := by
  let f := fun k : ℕ => g (k+N)
  have mon : Monotone f := monotone_nat_of_le_succ fun k => by
    unfold f
    rw [show k+1+N=k+N+1 by omega]
    exact (step _ (by omega)).1
  have anti : Antitone (fun k : ℕ => u (k+N)) := antitone_nat_of_succ_le fun k => by
    rw [show k+1+N=k+N+1 by omega]
    exact (step _ (by omega)).2.1
  have m (k : ℕ) : f k ≤ b := by
    have H := anti (Nat.zero_le k)
    change u (k+N) ≤ u (0+N) at H
    rw [zero_add] at H
    exact (step _ (by omega : N ≤ k+N)).2.2.trans (H.trans hi)
  have bd : BddAbove (Set.range f) := ⟨b,by rintro _ ⟨k,rfl⟩;exact m k⟩
  refine ⟨⨆ i, f i,(tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup mon bd),
    lo.trans ?_,ciSup_le m⟩
  simpa only [f,zero_add] using le_ciSup bd 0

def test (p : ℕ) : Bool :=
  if p ≤ 32 then decide p.Prime
  else if p ≤ 1024 then decide (p.gcd 200560490130 = 1)
  else decide p.Prime

theorem correct (p : ℕ) : test p = true ↔ p.Prime := by
  unfold test
  split
  · simp
  split
  swap
  · simp
  rw [decide_eq_true_eq]
  have C : ∀ i : Fin 33, 2 ≤ i.val → i.val.Prime → i.val ∣ 200560490130 := by decide +kernel
  constructor
  · intro h
    by_contra np
    have d := Nat.minFac_prime (by omega : p ≠ 1)
    have D := Nat.minFac_sq_le_self (by omega) np
    have top : p.minFac < 33 := by nlinarith
    have div := C ⟨_,top⟩ d.two_le d
    have H := Nat.dvd_gcd (Nat.minFac_dvd p) div
    rw [h] at H
    have := Nat.eq_one_of_dvd_one H
    exact d.ne_one this
  intro hp
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 200560490130 = 2*3*5*7*11*13*17*19*23*29*31 by decide]
  simp only [hp.dvd_mul]
  have D (i : ℕ) (u : 0 < i) (v : i ≤ 31) : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt u (by omega)
  simp [D _ (by decide : 0 < 2) (by decide), D 3 (by decide) (by decide),
    D 5 (by decide) (by decide), D 7 (by decide) (by decide), D 11 (by decide) (by decide),
    D 13 (by decide) (by decide), D 17 (by decide) (by decide), D 19 (by decide) (by decide),
    D 23 (by decide) (by decide), D 29 (by decide) (by decide), D 31 (by decide) (by decide)]

def rationalFactor (p : ℕ) : ℚ :=
  if test p then (if p%5=1 ∨ p%5=4 then 1-1/((p:ℚ)-1)^2
    else if p=5 then 1 else 1+1/((p:ℚ)^2-1)) else 1

def productQ : ℕ → ℚ
  | 0 => 1
  | n+1 => productQ n * rationalFactor (n+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem checkProduct : (1525/1000 : ℚ) ≤ productQ 1024 * (1023/1024) ∧
    productQ 1024 * (1024/1023) ≤ 1528/1000 := by decide +kernel

noncomputable def factor (p : ℕ) : ℝ :=
  if p.Prime then (if p%5=1 ∨ p%5=4 then 1-1/((p:ℝ)-1)^2
    else if p=5 then 1 else 1+1/((p:ℝ)^2-1)) else 1

noncomputable def P (n : ℕ) := ∏ p ∈ range (n+1), factor p

theorem Pnext (n) : P (n+1) = P n * factor (n+1) := prod_range_succ _ _

theorem factorBounds (n : ℕ) (hn : 2 ≤ n) :
    1-1/(n:ℝ)^2 ≤ factor (n+1) ∧ factor (n+1) ≤ 1+1/((n:ℝ)^2-1) := by
  have B : (2:ℝ) ≤ n := by exact_mod_cast hn
  have T : 0 < (n:ℝ)^2-1 := by nlinarith
  have U : (n:ℝ)^2-1 ≤ ((n:ℝ)+1)^2-1 := by nlinarith
  have D := one_div_le_one_div_of_le T U
  have Z : 0 ≤ 1/((n:ℝ)^2-1) := by positivity
  have V : 0 ≤ 1/(((n:ℝ)+1)^2-1) := div_nonneg zero_le_one (by linarith)
  have W : 0 ≤ 1/(n:ℝ)^2 := by positivity
  unfold factor
  rw [Nat.cast_succ,add_sub_cancel_right]
  split_ifs <;> constructor <;> linarith

theorem castP (n : ℕ) : P n = (productQ n:ℝ) := by
  induction n with
  | zero => norm_num [P,factor,productQ]
  | succ n ih =>
    rw [Pnext,ih,productQ,Rat.cast_mul]
    simp [rationalFactor,correct,factor,apply_ite Rat.cast]

theorem startP : 1.525 ≤ P 1024 * (1-1/(1024:ℝ)) ∧ P 1024 / (1-1/(1024:ℝ)) ≤ 1.528 := by
  have lift (x : ℚ) (a : (1525/1000:ℚ) ≤ x*(1023/1024))
      (b : x*(1024/1023) ≤ (1528/1000:ℚ)) :
      1.525 ≤ (x:ℝ)*(1-1/(1024:ℝ)) ∧ (x:ℝ)/(1-1/(1024:ℝ)) ≤ 1.528 := by
    have A := (Rat.cast_le (K := ℝ)).mpr a
    have B := (Rat.cast_le (K := ℝ)).mpr b
    push_cast at A B
    constructor
    · linarith
    apply (div_le_iff₀ (by norm_num)).mpr
    linarith
  rw [castP]
  exact lift _ checkProduct.1 checkProduct.2

theorem positiveP (n : ℕ) (hn : 1024 ≤ n) : 0 ≤ P n := by
  induction n, hn using Nat.le_induction with
  | base => linarith [startP.1]
  | succ n h ih =>
    rw [Pnext]
    apply mul_nonneg ih
    refine le_trans ?_ (factorBounds n (by omega)).1
    have T : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))

theorem limitP : ∃ c : ℝ, Tendsto P atTop (nhds c) ∧ 1.525 ≤ c ∧ c ≤ 1.528 := by
  let G := fun n : ℕ => P n * (1-1/(n:ℝ))
  let U := fun n : ℕ => P n / (1-1/(n:ℝ))
  have step (n : ℕ) (hn : 1024 ≤ n) : G n ≤ G (n+1) ∧ U (n+1) ≤ U n ∧ G n ≤ U n := by
    have B : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have D : 0 < (n:ℝ)^2-1 := by nlinarith
    have S : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    have T : 0 < 1-1/((n:ℝ)+1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    have F := factorBounds n (by omega)
    have J := positiveP n hn
    unfold G U
    rw [Pnext,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · calc
        _ = P n * (1-1/(n:ℝ)^2) * (1-1/((n:ℝ)+1)) := by field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left F.1 J) T.le
    · calc
        _ ≤ P n * (1+1/((n:ℝ)^2-1)) / (1-1/((n:ℝ)+1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left F.2 J) T.le
        _ = _ := by rw [div_eq_div_iff T.ne' S.ne'];field_simp;ring
    have Z : 1-1/(n:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    exact (mul_le_of_le_one_right J Z).trans (le_div_iff₀ S |>.mpr (mul_le_of_le_one_right J Z))
  obtain ⟨c,hc,lo,hi⟩ := enclosed G U 1024 1.525 1.528 startP.1 startP.2 step
  refine ⟨c,?_,lo,hi⟩
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => 1-1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub inv
  have L := hc.div lim one_ne_zero
  rw [div_one] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have E : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have S : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr E)
  exact mul_div_cancel_right₀ _ S.ne'

end FiveFactors

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R3.H1 := FiveFactors.limitP
