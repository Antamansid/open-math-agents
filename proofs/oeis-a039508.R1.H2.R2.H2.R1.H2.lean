import OMAReductions.R_oeis_a039508_R1_H2_R2_H2_R1

import Mathlib

open OMA.S_oeis_a039508 Finset Function
namespace Weight5
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/718f646b877514e260b55f139c8bf2132c732dfd/proofs/CollatzConjecture.collatz_conjecture.R3.H1.R2.H1.lean#L10-L58 (via LTS Wiki)
-- Reworked for multiplicative weights 708 and 1225 in place of 1 and 2.
def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 5) / 2
def cost (n : ℕ) := if n % 2 = 0 then 708 else 1225

def wt : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => cost n * wt k (step n)

private theorem pair_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; omega

private theorem lift_step (a x : ℕ) : step (a + 2 * x) =
    step a + (if a % 2 = 0 then 1 else 3) * x := by
  unfold step
  by_cases h : a % 2 = 0 <;> simp [Nat.add_mod, h] <;> omega

private theorem child_sum (k a d : ℕ) (hd : Odd d)
    (ih : ∀ b e : ℕ, Odd e → ∑ i ∈ range (2 ^ k), wt k (b + e * i) = 1933 ^ k) :
    ∑ i ∈ range (2 ^ k), wt (k + 1) (a + 2 * (d * i)) = cost a * 1933 ^ k := by
  let e := if a % 2 = 0 then d else 3 * d
  have he : Odd e := by
    unfold e
    split
    · exact hd
    · exact (by decide : Odd 3).mul hd
  have eqn (i : ℕ) : wt (k + 1) (a + 2 * (d * i)) = cost a * wt k (step a + e * i) := by
    simp only [wt, lift_step, cost, Nat.add_mul_mod_self_left]
    by_cases h : a % 2 = 0 <;> simp [e, h, Nat.mul_assoc]
  simp_rw [eqn]
  rw [← mul_sum, ih _ _ he]

/-- Splitting the progression into its even and odd positions gives two odd-step
progressions. Their weights acquire factors 708 and 1225, respectively, in some order. -/
private theorem parity_weight_sum (k b d : ℕ) (hd : Odd d) :
    ∑ i ∈ range (2 ^ k), wt k (b + d * i) = 1933 ^ k := by
  induction k generalizing b d with
  | zero => simp [wt]
  | succ k ih =>
    rw [pow_succ', pair_sum, sum_add_distrib]
    have even_seed (i : ℕ) : b + d * (2 * i) = b + 2 * (d * i) := by ring
    have odd_seed (i : ℕ) : b + d * (2 * i + 1) = (b + d) + 2 * (d * i) := by ring
    simp_rw [even_seed, odd_seed]
    rw [child_sum k b d hd ih, child_sum k (b + d) d hd ih, pow_succ]
    obtain ⟨t, ht⟩ := hd
    unfold cost
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (b + d) % 2 = 1 by omega]; simp; ring
    · rw [h, show (b + d) % 2 = 0 by omega]; simp; ring




private theorem moment (k n x : ℕ) (hn : 4000 ≤ n)
    (hx : ∀ j ≤ 2*k, n ≤ T^[j] x) :
    1000^(2*k) * n ≤ (wt k x)^2 * x := by
  induction k generalizing x with
  | zero => simpa [wt] using hx 0 (by omega)
  | succ k ih =>
    have hnx : n ≤ x := hx 0 (by omega)
    have hstep : ∃ t ≤ 2, T^[t] x = step x := by
      by_cases h : x%2 = 0
      · refine ⟨1,by decide,?_⟩
        change T x = step x
        simp [T,step,h]
      · refine ⟨2,by decide,?_⟩
        change T (T x) = step x
        simp [step,T,h,show (3*x+5)%2=0 by omega]
    obtain ⟨t,ht,he⟩ := hstep
    have H := ih (step x) (by
      intro j hj
      rw [← he, ← iterate_add_apply]
      exact hx _ (by omega))
    have L : 1000^2 * step x ≤ (cost x)^2 * x := by
      unfold step cost
      split <;> norm_num <;> omega
    rw [wt, mul_pow, Nat.mul_succ, pow_add]
    calc
      _ = 1000^2 * (1000^(2*k) * n) := by ring
      _ ≤ 1000^2 * (wt k (step x)^2 * step x) := Nat.mul_le_mul_left _ H
      _ = wt k (step x)^2 * (1000^2 * step x) := by ring
      _ ≤ wt k (step x)^2 * (cost x^2 * x) := Nat.mul_le_mul_left _ L
      _ = _ := by ring


theorem product (k x : ℕ) :
    wt k x = ∏ j ∈ range k, cost (step^[j] x) := by
  induction k generalizing x with
  | zero => simp [wt]
  | succ k ih =>
    rw [prod_range_succ',wt,ih]
    simp only [iterate_succ_apply,iterate_zero_apply,mul_comm]

theorem drift : ∀ x k : ℕ, 4000 ≤ x →
    (let S : ℕ → ℕ := fun y => if y%2=0 then y/2 else (3*y+5)/2
    ∏ j ∈ range k, if (S^[j] x)%2=0 then (708:ℕ) else 1225) < 1000^k →
    ∃ i ≤ 2*k, T^[i] x < x := by
  intro x k hx h
  change (∏ j ∈ range k, cost (step^[j] x)) < 1000^k at h
  rw [← product] at h
  by_contra! no
  have hh := Nat.le_of_mul_le_mul_right (moment k x x hx no) (by omega)
  rw [mul_comm 2 k,pow_mul] at hh
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left h (by decide))

theorem affine (h r : ℕ) : ∃ c : ℕ, Odd c ∧
    ∀ q : ℕ, step^[h] (r+2^h*q) = step^[h] r + c*q := by
  induction h generalizing r with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ h ih =>
    obtain ⟨c,hc,he⟩ := ih (step r)
    let m := if r%2=0 then 1 else 3
    have hm : Odd m := by dsimp [m]; split <;> decide
    refine ⟨c*m,hc.mul hm,fun q => ?_⟩
    rw [iterate_succ_apply,iterate_succ_apply (f:=step) (x:=r),pow_succ',
      mul_assoc,lift_step]
    by_cases a : r%2=0
    · simpa [a,m] using he q
    · simpa [a,m,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he (3*q)
theorem split (h k x : ℕ) :
    wt (h+k) x = wt h x * wt k (step^[h] x) := by
  induction h generalizing x with
  | zero => simp [wt]
  | succ h ih =>
    rw [Nat.succ_add,wt,wt,iterate_succ_apply,ih,mul_assoc]

theorem cap (h x : ℕ) : wt h x ≤ 1225^h := by
  induction h generalizing x with
  | zero => simp [wt]
  | succ h ih =>
    rw [wt,pow_succ']
    exact Nat.mul_le_mul (by unfold cost; split <;> decide) (ih _)

def heavy (h r D k : ℕ) := (range (2^k)).filter fun i =>
  1000^(h+k) ≤ wt (h+k) (r+2^h*(D*i))

theorem sparse (h r D k : ℕ) (odd : Odd D) :
    (heavy h r D k).card * 1000^(h+k) ≤ 1225^h * 1933^k := by
  obtain ⟨c,hc,hem⟩ := affine h r
  let W := fun i => wt k (step^[h] r+c*D*i)
  have aux (i : ℕ) (hi : i ∈ heavy h r D k) : 1000^(h+k) ≤ 1225^h * W i := by
    have e := (mem_filter.mp hi).2
    rw [split,hem,← mul_assoc c] at e
    exact e.trans (Nat.mul_le_mul_right _ (cap _ _))
  calc
    _ = ∑ _i ∈ heavy h r D k, 1000^(h+k) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ heavy h r D k, 1225^h * W i := sum_le_sum aux
    _ ≤ ∑ i ∈ range (2^k), 1225^h * W i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (1225^h * ·) (parity_weight_sum k _ _ (hc.mul odd))

open Classical in
noncomputable def slow (r D k : ℕ) := (range (2^k)).filter fun i =>
  let x := r+1024*(D*i)
  ∀ j ≤ 2*(10+k), x ≤ T^[j] x

theorem slow_bound (r D k : ℕ) (hr : 4000 ≤ r) (odd : Odd D) :
    (slow r D k).card * 1000^k ≤ 8*1933^k := by
  have sub : slow r D k ⊆ heavy 10 r D k := by
    intro i hi
    obtain ⟨lt,h⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨lt,le_of_not_gt (fun e => ?_)⟩
    obtain ⟨j,hj,hlt⟩ := drift (r+1024*(D*i)) (10+k) (by omega)
      (by change (∏ j ∈ range (10+k), cost (step^[j] _)) < _; rw [← product]; exact e)
    exact (h j hj).not_gt hlt
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000^10)
  calc
    _ = (slow r D k).card * 1000^(10+k) := by rw [pow_add]; ring
    _ ≤ (heavy 10 r D k).card * 1000^(10+k) := Nat.mul_le_mul_right _ (card_le_card sub)
    _ ≤ 1225^10 * 1933^k := sparse _ _ _ _ odd
    _ ≤ (1000^10*8)*1933^k := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem millionth (r D : ℕ) (hr : 4000 ≤ r) (odd : Odd D) :
    (slow r D 512).card * 1000000 < 2^512 := by
  apply Nat.lt_of_mul_lt_mul_right (a := 1000^512)
  calc
    _ = (slow r D 512).card * 1000^512 * 1000000 := by rw [Nat.mul_right_comm]
    _ ≤ 8*1933^512*1000000 := Nat.mul_le_mul_right _ (slow_bound _ _ _ hr odd)
    _ < _ := by decide +kernel
end Weight5

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R2_H2_R1.H2 := Weight5.drift
