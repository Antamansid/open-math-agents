import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R3
import Mathlib

/-! A two-sided finite peak inequality.

On a segment staying at or above a billion, rounding costs at most
one part in ten billion per step on the logarithmic scale. A lower
factor of 1 - k / 10^10 therefore suffices after k steps. A minimum
has room on at least one side for a near-return of the exponent walk.
The two tests use opposite sides of the irrational rotation, as suggested
by the phase calculation in Desk note 2494676. Only explicit integer
comparisons are required here, with no equidistribution assumption. -/

namespace JugglerPeaks
open JugglerConjecture Filter Real

lemma log_high {z : ℕ} (hz : 1000000000 ≤ z) : 10 ≤ log z := by
  have hh : (1000000000 : ℝ) ≤ z := by exact_mod_cast hz
  rw [Real.le_log_iff_exp_le (by linarith)]
  calc
    rexp 10 = rexp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3:ℝ)^10 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ _ := by linarith

lemma loss {z : ℕ} (hz : 1000000000 ≤ z) :
    10000000000 * log ((z:ℝ)+1) ≤ 10000000001 * log z := by
  have hh : (1000000000 : ℝ) ≤ z := by exact_mod_cast hz
  have hp : (0 : ℝ) < z := by linarith
  have hd := log_le_sub_one_of_pos (show (0:ℝ) < ((z:ℝ)+1)/z by positivity)
  rw [log_div (by positivity) hp.ne'] at hd
  have hu : ((z:ℝ)+1)/z ≤ 1 + (1:ℝ)/1000000000 := by
    rw [div_le_iff₀ hp]
    linarith
  linarith [log_high hz]

lemma bounds {n : ℕ} (hn : 1000000000 ≤ n) (hy : 1000000000 ≤ jugglerStep n) :
    ∃ b : ℕ, 2 * log (jugglerStep n) ≤ 3^b * log n ∧
      9999999999 * 3^b * log n ≤ 10000000000 * 2 * log (jugglerStep n) := by
  let b : ℕ := if Even n then 0 else 1
  let y := (n:ℝ)^((3:ℝ)^b / 2)
  have he : jugglerStep n = ⌊y⌋₊ := by
    dsimp [y,b,jugglerStep]
    split <;> simp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (jugglerStep n:ℝ) := by exact_mod_cast (show 0 < jugglerStep n by omega)
  have h1 : (jugglerStep n:ℝ) ≤ y := by rw [he]; exact Nat.floor_le (by unfold y; positivity)
  have h2 : y < (jugglerStep n:ℝ)+1 := by rw [he]; exact Nat.lt_floor_add_one _
  have hu := Real.log_le_log hp h1
  have hl := Real.log_le_log (hp.trans_le h1) h2.le
  have hlog : log y = (3:ℝ)^b / 2 * log n := Real.log_rpow hn' _
  refine ⟨b,by linarith,?_⟩
  linarith [loss hy,log_high hy]

lemma envelope (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = jugglerStep (x i)) (k : ℕ)
    (hy : ∀ i ≤ k, 1000000000 ≤ x i) :
    ∃ o : ℕ, 2^k * log (x k) ≤ 3^o * log (x 0) ∧
      (10000000000-(k:ℝ)) * 3^o * log (x 0) ≤ 10000000000 * 2^k * log (x k) := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨o,hu,hl⟩ := ih (fun i hi => hy i (by omega))
    obtain ⟨b,hb,hb'⟩ := bounds (hy k (by omega)) (by rw [← hx]; exact hy _ le_rfl)
    rw [← hx] at hb hb'
    refine ⟨o+b,?_,?_⟩
    · rw [pow_add (3:ℝ),pow_succ (2:ℝ)]
      linarith only [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2^k by positivity),
        mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 3^b by positivity)]
    · rw [pow_add (3:ℝ),pow_succ (2:ℝ),Nat.cast_succ]
      have h0 := log_high (hy 0 (Nat.zero_le _))
      have ht : 0 ≤ (k:ℝ) * 3^o * 3^b * log (x 0) :=
        mul_nonneg (by positivity) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 9999999999*3^b by positivity),
        mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 10000000000*2^k by positivity),ht]

lemma jump (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = jugglerStep (x i)) (k r : ℕ)
    (hk : k ≤ 10000000000) (hy : ∀ i ≤ k, 1000000000 ≤ x i) :
    (2:ℝ)^k * log (x k) ≤ 3^r * log (x 0) ∨
    (10000000000-(k:ℝ)) * 3^(r+1) * log (x 0) ≤ 10000000000 * 2^k * log (x k) := by
  obtain ⟨o,hu,hl⟩ := envelope x hx k hy
  have hp : 0 ≤ log (x 0) := by linarith [log_high (hy 0 (Nat.zero_le _))]
  rcases Nat.lt_or_ge r o with h|h
  · right
    refine le_trans ?_ hl
    have hh : 0 ≤ 10000000000-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast hk)
    gcongr
    · norm_num
    · exact h
  · left
    refine hu.trans ?_
    gcongr
    norm_num

lemma forward (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = jugglerStep (x i)) (k r : ℕ)
    (hk : k ≤ 10000000000) (hy : ∀ i ≤ k, 1000000000 ≤ x i)
    (hmin : x 0 ≤ x k)
    (h1 : 3^r < 2^k)
    (h2 : 37499 * 10000000000 * 2^k < 12500 * (10000000000 - k) * 3^(r+1)) :
    37499 * log (x 0) ≤ 12500 * log (x k) := by
  have hp : 0 < log (x 0) := by linarith [log_high (hy 0 (Nat.zero_le _))]
  rcases jump x hx k r hk hy with h|h
  · have hs : (3:ℝ)^r < 2^k := by exact_mod_cast h1
    have hm := Real.log_le_log (show (0:ℝ) < x 0 by
      exact_mod_cast (show 0 < x 0 by have := hy 0 (Nat.zero_le _); omega))
      (show (x 0:ℝ) ≤ x k by exact_mod_cast hmin)
    exact False.elim ((mul_lt_mul_of_pos_right hs hp).not_ge
      ((mul_le_mul_of_nonneg_left hm (by positivity)).trans h))
  · have hs : (37499:ℝ) * 10000000000 * 2^k < 12500 * (10000000000 - (k:ℝ)) * 3^(r+1) := by
      rw [← Nat.cast_ofNat (n:=10000000000),← Nat.cast_sub hk]
      exact_mod_cast h2
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10000000000 * 2^k by positivity)
    linarith only [mul_lt_mul_of_pos_right hs hp,h]

lemma backward (x : ℕ → ℕ) (hx : ∀ i, x (i+1) = jugglerStep (x i)) (k r : ℕ)
    (hk : k ≤ 10000000000) (hy : ∀ i ≤ k, 1000000000 ≤ x i)
    (hmin : x k ≤ x 0)
    (h1 : 10000000000 * 2^k < (10000000000 - k) * 3^(r+1))
    (h2 : 37499 * 3^r < 12500 * 2^k) :
    37499 * log (x k) ≤ 12500 * log (x 0) := by
  have hp : 0 < log (x k) := by linarith [log_high (hy k le_rfl)]
  have hp' : 0 < log (x 0) := by linarith [log_high (hy 0 (Nat.zero_le _))]
  rcases jump x hx k r hk hy with h|h
  · have hs : (37499:ℝ) * 3^r < 12500 * 2^k := by exact_mod_cast h2
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^r by positivity)
    linarith only [mul_lt_mul_of_pos_right hs hp,h]
  · have hs : (10000000000:ℝ) * 2^k < (10000000000-(k:ℝ)) * 3^(r+1) := by
      rw [← Nat.cast_ofNat (n:=10000000000),← Nat.cast_sub hk]
      exact_mod_cast h1
    have hm := Real.log_le_log (show (0:ℝ) < x k by
      exact_mod_cast (show 0 < x k by have := hy k le_rfl; omega))
      (show (x k:ℝ) ≤ x 0 by exact_mod_cast hmin)
    exact False.elim ((mul_lt_mul_of_pos_right hs hp').not_ge
      (h.trans (mul_le_mul_of_nonneg_left hm (by positivity))))

lemma powers {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 37499 * log a ≤ 12500 * log b) : a^37499 ≤ b^12500 := by
  have aux (i j : ℕ) (hij : (i:ℝ)*log a ≤ (j:ℝ)*log b) : a^i ≤ b^j := by
    have hh : (a:ℝ)^i ≤ (b:ℝ)^j := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      exact hij
    exact_mod_cast hh
  apply aux
  simpa only [Nat.cast_ofNat] using h

theorem peak (n B : ℕ) (hb : 1000000000 ≤ B)
    (hy : ∀ i : ℕ, i < 50508 → B ≤ jugglerStep^[i] n) :
    ∃ i : ℕ, i < 50508 ∧ B^37499 ≤ (jugglerStep^[i] n)^12500 := by
  let x (i : ℕ) := jugglerStep^[i] n
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.range 50508) x
    ⟨0,Finset.mem_range.mpr (by decide)⟩
  rw [Finset.mem_range] at hm
  have high (i : ℕ) (hi : i < 50508) : 1000000000 ≤ x i := hb.trans (hy i hi)
  have pos (i : ℕ) (hi : i < 50508) : 0 < x i := lt_of_lt_of_le (by decide) (high i hi)
  have step (t : ℕ) (i : ℕ) : x (t+(i+1)) = jugglerStep (x (t+i)) := by
    rw [← add_assoc]
    exact Function.iterate_succ_apply' _ _ _
  by_cases hm' : m < 25781
  · have hh : m + 24727 < 50508 := by omega
    have hu := forward (fun i => x (m+i)) (step m) 24727 15601 (by decide)
      (fun i hi => high (m+i) (by omega))
      (by rw [add_zero]; exact hmin _ (Finset.mem_range.mpr hh))
      (by decide +kernel) (by decide +kernel)
    rw [add_zero] at hu
    exact ⟨_,hh,(Nat.pow_le_pow_left (hy m hm) _).trans (powers (pos m hm) (pos _ hh) hu)⟩
  · let t := m - 25781
    have ht : t + 25781 = m := Nat.sub_add_cancel (by omega)
    have hlt : t < 50508 := by omega
    have hu := backward (fun i => x (t+i)) (step t) 25781 16265 (by decide)
      (fun i hi => high (t+i) (by omega))
      (by rw [ht,add_zero]; exact hmin _ (Finset.mem_range.mpr hlt))
      (by decide +kernel) (by decide +kernel)
    rw [ht,add_zero] at hu
    exact ⟨_,hlt,(Nat.pow_le_pow_left (hy m hm) _).trans (powers (pos m hm) (pos _ hlt) hu)⟩

end JugglerPeaks

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R3.H1 :=
  JugglerPeaks.peak
