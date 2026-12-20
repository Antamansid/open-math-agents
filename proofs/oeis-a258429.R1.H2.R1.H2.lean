import OMAReductions.R_oeis_a258429_R1_H2_R1
/-! Chebyshev discrepancy bounds the permitted total multiplicity.
The full prime number theorem is not needed. -/
open Finset Filter Real

lemma log_budget (y E : ℕ) (_hy : 0 < y)
    (h : 2^E * (∏ p ∈ Nat.primesLE y, p)^2 ≤ (y^(Nat.primeCounting y))^2) :
    E * log 2 ≤ 2*((y.primeCounting : ℝ)*log y - Chebyshev.theta y) := by
  have hp (p : ℕ) (h : p ∈ y.primesLE) : (0 : ℝ) < p := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
  have hpos := prod_pos hp
  have hl : (2:ℝ)^E * (∏ p ∈ Nat.primesLE y, (p:ℝ))^2 ≤
      ((y:ℝ)^y.primeCounting)^2 := by
    have H := Nat.cast_le (α := ℝ) |>.mpr h
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat] using H
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_prod (fun p h => (hp p h).ne'),Real.log_pow,Real.log_pow] at he
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  push_cast at he
  linarith

theorem OMA.solution : OMA.R_oeis_a258429_R1_H2_R1.H2 := by
  obtain ⟨B,hB,hbo⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_nonneg
  obtain ⟨X,hX⟩ := eventually_atTop.1 hbo.bound
  obtain ⟨J,hJ⟩ := exists_nat_gt X
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (8*B / (log 2)^2)
  refine ⟨C,J,?_⟩
  intro j E hj y h
  have hy : 1 < y := by
    unfold y
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have ly : 0 < log (y:ℝ) := Real.log_pos (by exact_mod_cast hy)
  have hxy : X ≤ (y : ℝ) := by
    apply hJ.le.trans
    have := Nat.lt_two_pow_self (n:=j)
    exact_mod_cast (show J ≤ y by unfold y;omega)
  have ho := hX y hxy
  change ‖((⌊(y : ℝ)⌋₊.primeCounting : ℝ) - Chebyshev.theta y / log y)‖ ≤
    B * ‖(y : ℝ) / log y^2‖ at ho
  rw [Nat.floor_natCast, Real.norm_of_nonneg (by positivity : 0 ≤ (y:ℝ) / log y^2)] at ho
  have ht := le_trans (le_abs_self _) (show
    |(y.primeCounting:ℝ)-Chebyshev.theta y/log y| ≤ _ from ho)
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log y))
  have hi : ((y.primeCounting:ℝ)*log y-Chebyshev.theta y)*log y ≤ B*y := by
    calc
      _ = ((y.primeCounting:ℝ)-Chebyshev.theta y/log y)*log y^2 := by field_simp
      _ ≤ _ := hh
      _ = _ := by field_simp
  have he := log_budget y E (by omega) h
  have hlj : (j:ℝ)*log 2 ≤ log (y:ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2^j ≤ y by unfold y;omega)
  have hc := (div_lt_iff₀ (by positivity : 0 < log 2^2)).mp hC
  have hr : (j:ℝ)*E ≤ (C:ℝ)*2^j := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2^2)
    calc
      _ = ((E:ℝ)*log 2)*((j:ℝ)*log 2) := by ring
      _ ≤ ((E:ℝ)*log 2)*log y := mul_le_mul_of_nonneg_left hlj (by positivity)
      _ ≤ 2*((y.primeCounting:ℝ)*log y - Chebyshev.theta y)*log y :=
        mul_le_mul_of_nonneg_right he ly.le
      _ ≤ 2*(B*y) := by linarith
      _ = 8*B*(2:ℝ)^j := by unfold y;push_cast;ring
      _ ≤ (C * log 2^2:ℝ)*2^j := mul_le_mul_of_nonneg_right hc.le (by positivity)
      _ = _ := by ring
  exact_mod_cast hr
