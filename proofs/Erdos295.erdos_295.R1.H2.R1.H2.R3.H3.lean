import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R3
import Mathlib

namespace EgyptianTail
open Finset

/-- A lower bound for primorials, above a fixed cutoff. -/
theorem big (n : ℕ) (hn : 67108864 ≤ n) : 2^(31*n) ≤ (primorial n)^32 := by
  have hn' : (67108864:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let s := Real.sqrt n
  have hs : s^2 = (n:ℝ) := Real.sq_sqrt hn0.le
  have h64 : 8192 ≤ s := by
    have := Real.sqrt_nonneg (n:ℝ)
    dsimp [s] at *
    nlinarith
  have hl : Real.log n ≤ s/4096 + 17 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s/8192 by linarith)
    rw [Real.log_div (by linarith) (by norm_num),
      show (8192:ℝ) = 2^13 by norm_num,Real.log_pow] at h
    have he : Real.log s = Real.log n/2 := Real.log_sqrt hn0.le
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hl' : Real.log ((n:ℝ)+1) ≤ s/4096+18 := by
    have h := Real.log_le_log (by linarith : 0 < (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [Real.log_mul (by norm_num) hn0.ne'] at h
    linarith [Real.log_two_lt_d9]
  have ht := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast] at ht
  have hp := primorial_pos n
  have ht' : (31*(n:ℝ))*Real.log 2 ≤ 32*Real.log (primorial n) := by
    have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ s by linarith)
    have h2 := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hn0.le
    change (n:ℝ)*Real.log 2 - Real.log ((n:ℝ)+1) - 2*s*Real.log n ≤ _ at ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h64) (show 0 ≤ s by linarith)]
  have he : (2:ℝ)^(31*n) ≤ (primorial n:ℝ)^32 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    exact ht'
  exact_mod_cast he


theorem price_bound (N A z : ℕ) (hn : 100000000 ≤ N) (hz : 1 ≤ z)
    (W : Finset ℕ) (hcard : W.card ≤ 8*A) (hw : ∀ x ∈ W, 0 < x ∧ x ≤ z)
    (hpr : ∀ p : ℕ, p.Prime → N/4 < p → p ≤ (4*N/5) → ∃ x ∈ W, p ∣ x) :
    2^N ≤ z^(32*A) := by
  let P := ∏ x ∈ W, x
  have hp0 : 0 < P := prod_pos (fun i hi => (hw i hi).1)
  have hd : primorial ((4*N/5)) ∣ primorial (N/4)*P := by
    unfold primorial
    apply prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hl,hr⟩ := mem_filter.mp hp
    have := mem_range.mp hl
    by_cases h : p ≤ N/4
    · exact dvd_mul_of_dvd_left (hr.dvd_primorial_iff.mpr h) _
    · obtain ⟨x,hx,hp⟩ := hpr p hr (by omega) (by omega)
      exact dvd_mul_of_dvd_right (hp.trans (dvd_prod_of_mem _ hx)) _
  have hu : P ≤ z^(8*A) := by
    refine le_trans ?_ (Nat.pow_le_pow_right hz hcard)
    simpa using (prod_le_prod' (s := W) (f := fun x => x) (g := fun _ => z)
      (fun x hx => (hw x hx).2))
  have hs : 2^(31*(4*N/5)) ≤ 2^(64*(N/4)) * z^(256*A) := by
    have hl := Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) hp0) hd
    refine (big (4*N/5) (by omega)).trans ?_
    have he := Nat.pow_le_pow_left (hl.trans (Nat.mul_le_mul (primorial_le_four_pow _) hu)) 32
    rw [mul_pow,← pow_mul,← pow_mul,show (4:ℕ)^(N/4*32) = 2^(64*(N/4)) from
      calc
        _ = (2^2)^(N/4*32) := rfl
        _ = _ := by rw [← pow_mul,show 2*(N/4*32)=64*(N/4) by omega],show 8*A*32=256*A by omega] at he
    exact he
  have hs' : 2^(N*8) ≤ z^(256*A) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(64*(N/4)))
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans hs
  rw [show 256*A=32*A*8 by omega,pow_mul,pow_mul] at hs'
  exact (Nat.pow_le_pow_iff_left (by decide : (8:ℕ) ≠ 0)).mp hs'

end EgyptianTail

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R3.H3 := EgyptianTail.price_bound
