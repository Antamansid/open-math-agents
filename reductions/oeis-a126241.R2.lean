import OMAStatements.S_oeis_a126241
import Mathlib

/-! A shortest counterexample across all starting values has a simple
excursion: its final value is strictly below every interior value and
there is no repeated value before the endpoint. This still permits a
return to the starting value at the last step. No finiteness of either
stopping time is assumed. -/

namespace OMA.R_oeis_a126241_R2
open OMA.S_oeis_a126241 Finset Function

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H2.R1.lean
-- Credit: @ubuwaits (count_next and coefficient_lower adapted to oddSteps)
lemma count (n i : ℕ) : oddSteps n (i+1) = oddSteps n i + T^[i] n % 2 := by
  unfold oddSteps
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem, h]
    exact fun hi => (lt_irrefl i) (mem_range.mp (mem_filter.mp hi).1)
  · rw [show T^[i] n % 2 = 0 by omega, Nat.add_zero]

lemma prior (n i : ℕ) (h : 2^i ≤ 3^oddSteps n i) : n ≤ T^[i] n := by
  have lower (j : ℕ) : 3^oddSteps n j * n ≤ 2^j * T^[j] n := by
    induction j with
    | zero => simp [oddSteps]
    | succ j ih =>
      have step : 2 * T^[j+1] n =
          if T^[j] n % 2 = 1 then 3 * T^[j] n + 1 else T^[j] n := by
        rw [iterate_succ_apply']
        unfold T
        split_ifs <;> omega
      rw [pow_succ (2:ℕ), Nat.mul_assoc (2^j) 2, step, count]
      rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with he|ho
      · simpa [he] using ih
      · rw [ho, if_pos rfl, pow_succ]
        nlinarith only [ih, Nat.zero_le (2^j)]
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right n h).trans (lower i)) (by positivity)

/-- Structural restriction from minimal length. The shorter-prefix
premise is over all seeds, so one may restart at an interior minimum. -/
def H1 : Prop :=
  ∀ d : ℕ, (∀ l < d, ∀ m : ℕ, 2 ≤ m → 3^oddSteps m l < 2^l →
      ∃ j ≤ l, T^[j] m < m) →
    ∀ n : ℕ, 2 ≤ n → IsCoefTime n d → n ≤ T^[d] n →
      (∀ i : ℕ, 0 < i → i < d → T^[d] n < T^[i] n) ∧
      Set.InjOn (fun i : ℕ => T^[i] n) (Set.Iio d)

/-- Open case: a simple excursion ending below all its interior values. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → IsCoefTime n d →
    (∀ i : ℕ, 0 < i → i < d → T^[d] n < T^[i] n) →
    Set.InjOn (fun i : ℕ => T^[i] n) (Set.Iio d) → T^[d] n < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126241.main := by
  intro cut simple
  have drop (d : ℕ) : ∀ n : ℕ, 2 ≤ n → 3^oddSteps n d < 2^d →
      ∃ j ≤ d, T^[j] n < n := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hn hc
      by_cases hp : ∀ i < d, 2^i ≤ 3^oddSteps n i
      · refine ⟨d, le_rfl, ?_⟩
        by_contra! hstay
        obtain ⟨low,inj⟩ := cut d ih n hn ⟨hc,hp⟩ hstay
        exact hstay.not_gt (simple n d hn ⟨hc,hp⟩ low inj)
      · push Not at hp
        obtain ⟨i,hi,cross⟩ := hp
        obtain ⟨j,hj,h⟩ := ih i hi n hn cross
        exact ⟨j,hj.trans hi.le,h⟩
  intro n hn d
  constructor
  · rintro ⟨_,hd,early⟩
    refine ⟨lt_of_not_ge (fun h => hd.not_ge (prior n d h)), ?_⟩
    intro i hi
    by_contra! hc
    obtain ⟨j,hj,h⟩ := drop i n hn hc
    cases j with
    | zero => simp at h
    | succ j => exact h.not_ge (early _ (by omega) (hj.trans_lt hi))
  · rintro ⟨hc,hp⟩
    obtain ⟨j,hj,h⟩ := drop d n hn hc
    have eq := hj.antisymm (le_of_not_gt fun hlt => h.not_ge (prior n j (hp j hlt)))
    subst j
    have pos : d ≠ 0 := by rintro rfl; simp at h
    exact ⟨by omega,h,fun i _ hi => prior n i (hp i hi)⟩

end OMA.R_oeis_a126241_R2
