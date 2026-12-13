import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2
import Mathlib

/-!
Transfer a cardinal asymptotic to two shifted logarithmic weights.
The sets need not be nested. Below N / log³ N even a completely dense set
has negligible total weight. Outside it the normalized logarithms tend
uniformly to one.
-/
namespace PairTransfer
open Finset Filter
open scoped Topology

theorem upper (N a b : ℕ) (T : Finset ℕ) (h : T ⊆ Ioc 0 N)
    (hn : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    (∑ n ∈ T, Real.log (n + a : ℕ) * Real.log (n + b : ℕ)) ≤
      (T.card : ℝ) * (Real.log N + Real.log 2)^2 := by
  have ht (n : ℕ) (hn' : n ∈ T) (c : ℕ) (hc : c ≤ N) :
      Real.log (n + c : ℕ) ≤ Real.log N + Real.log 2 := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (h hn')
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show n+c ≤ N*2 by omega))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun n hn' => ?_)
  rw [sq]
  exact mul_le_mul (ht n hn' a ha) (ht n hn' b hb) (Real.log_natCast_nonneg _)
    ((Real.log_natCast_nonneg _).trans (ht n hn' a ha))

theorem lower (N a b : ℕ) (T : Finset ℕ) (h : T ⊆ Ioc 0 N)
    (hn : 0 < N) (hl : 1 ≤ Real.log N) :
    let L := Real.log N
    let D := max 0 (L - 3 * Real.log L)
    (T.card : ℝ) * D^2 - N / L ≤
      ∑ n ∈ T, Real.log (n + a : ℕ) * Real.log (n + b : ℕ) := by
  intro L D
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hd : 0 ≤ D := le_max_left _ _
  have hx : D ≤ L := max_le hL.le (by linarith [Real.log_nonneg (show 1 ≤ L from hl)])
  let M := (N : ℝ) / L ^ 3
  let V := T.filter (fun n : ℕ => (n : ℝ) ≤ M)
  have hc : (V.card : ℝ) ≤ M := by
    have hs : V ⊆ Ioc 0 ⌊M⌋₊ := by
      intro n hn'
      obtain ⟨ht,hv⟩ := mem_filter.mp hn'
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (h ht)).1, Nat.le_floor hv⟩
    have hh := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at hh
    exact le_trans (by exact_mod_cast hh : (V.card : ℝ) ≤ (⌊M⌋₊ : ℝ))
      (Nat.floor_le (by unfold M; positivity))
  have small : (V.card : ℝ) * D^2 ≤ N / L := by
    calc
      _ ≤ M * L^2 := mul_le_mul hc (pow_le_pow_left₀ hd hx _) (by positivity)
        (by unfold M; positivity)
      _ = _ := by unfold M; field_simp
  have big (n : ℕ) (hv : ¬ (n : ℝ) ≤ M) (c : ℕ) : D ≤ Real.log (n+c : ℕ) := by
    apply max_le (Real.log_natCast_nonneg _)
    have hh := Real.log_le_log (show 0 < M by unfold M; positivity)
      ((lt_of_not_ge hv).le.trans (show (n : ℝ) ≤ (↑(n+c) : ℝ) by exact_mod_cast Nat.le_add_right _ _))
    unfold M at hh
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  refine sub_le_iff_le_add.mpr (le_trans ?_ (add_le_add_right small _))
  rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
  unfold V
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  split_ifs with hv
  · exact le_add_of_nonneg_left (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  · rw [add_zero, sq]
    exact mul_le_mul (big n hv a) (big n hv b) hd (Real.log_natCast_nonneg _)

theorem transfer (T : ℕ → Finset ℕ) (hT : ∀ N, T N ⊆ Ioc 0 N)
    (a b : ℕ) (C : ℝ)
    (h : Tendsto (fun N : ℕ => ((T N).card : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ T N, Real.log (n + a : ℕ) * Real.log (n + b : ℕ)) / (N : ℝ))
      atTop (𝓝 C) := by
  let L := fun n : ℕ => Real.log (n : ℝ)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h₀ : Tendsto (fun N => max 0 (1 - 3 * (Real.log (L N) / L N))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (0:ℝ))).max
      ((tendsto_const_nhds (x := (1:ℝ))).sub ((hh.comp hl).const_mul 3))
  have hi := hl.inv_tendsto_atTop
  have h₁ : Tendsto (fun N => 1 + Real.log 2 * (L N)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hi.const_mul (Real.log 2))
  have bot := (h.mul (h₀.pow 2)).sub hi
  have top := h.mul (h₁.pow 2)
  rw [one_pow, mul_one, sub_zero] at bot
  rw [one_pow, mul_one] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top
  · filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop 1)] with N hn hl'
    have hL : 0 < L N := lt_of_lt_of_le zero_lt_one hl'
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    have eq : max 0 (1 - 3 * (Real.log (L N) / L N)) =
        max 0 (L N - 3 * Real.log (L N)) / L N := by
      rw [← max_div_div_right hL.le, zero_div, sub_div, div_self hL.ne', mul_div_assoc]
    rw [eq]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lower N a b (T N) (hT N) hn hl') hN.le)
    rw [Pi.inv_apply]
    unfold L at *
    field_simp
  · filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop a, eventually_ge_atTop b] with N hn ha hb
    have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
    refine le_trans (div_le_div_of_nonneg_right (upper N a b (T N) (hT N) (by omega) ha hb) hN.le)
      (le_of_eq ?_)
    unfold L
    field_simp

end PairTransfer

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2.H2 := PairTransfer.transfer
