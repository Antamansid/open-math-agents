import OMAReductions.R_oeis_a339929_R1
import Mathlib

/-! A pathwise square-sum criterion for consecutive depth ratios.

Follow the parent of each table entry back to a root. Charge the square
of the jump from the preceding entry, separating positive and negative
jumps. We ask for a quadratic bound on each cumulative cost in the
depth. The argument allows individual jumps of order the depth and
also handles saturation at index one. -/

namespace OMA.R_oeis_a339929_R1_H2_R2

open OMA.S_oeis_a339929

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a339929.R1.lean#L15-L59 (via LTS Wiki)
-- Table lemmas by @RoaringRagnar, with the private parent definition expanded.
private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]

private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (n-1-a n^2-1+1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : 2+j-1-a (2+j)^2-1+1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]



private theorem edge (d u L k : ℝ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hu : L ≤ u^2+2) (hl : u^2 ≤ L ∨ (d = 1 ∧ 0 ≤ L)) :
    k * |3*L - (d^3-(d-1)^3)| ≤ (d^3-(d-1)^3) + 25*k^2*((u-d)^2+1) := by
  have hd2 : d^2 ≤ d^3-(d-1)^3 := by nlinarith
  have h1 : k ≤ k^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (u-d))
  have hk0 : 0 ≤ k := by linarith
  rw [← abs_of_nonneg hk0, ← abs_mul, abs_le, abs_of_nonneg hk0]
  constructor
  · rcases hl with h|⟨rfl,h⟩
    · linarith only [hd2, h1, hk0, h2, sq_nonneg (d+6*k*(u-d)),
        sq_nonneg (d+3*k), mul_le_mul_of_nonneg_left h hk0, sq_nonneg (k*(u-d)), sq_nonneg k,
        mul_nonneg hk0 (sq_nonneg (u-d))]
    · linarith only [h1,hk0,sq_nonneg k,mul_nonneg hk0 h,sq_nonneg (k*(u-1))]
  · linarith only [hd2,h1,hk0,h2,sq_nonneg (d-6*k*(u-d)),sq_nonneg (d-3*k),
      mul_le_mul_of_nonneg_left hu hk0,sq_nonneg (k*(u-d)),sq_nonneg k]

private theorem ratio (x y v k ε : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hk : 4 ≤ k) (_he : 0 < ε) (hkε : 6 ≤ (k-3)*ε) (hlarge : 3*k ≤ x)
    (h1 : k*|3*v-x^3| ≤ 2*x^3) (h2 : k*|3*(v+1)-y^3| ≤ 2*y^3) :
    |y/x-1| ≤ ε := by
  have hp : 0 < x := by linarith
  have hk0 : 0 ≤ k := by linarith
  have h3 : 3*k ≤ x^3 := by nlinarith [show 0 ≤ x*(x^2-1) by
                                         exact mul_nonneg hp.le (by nlinarith)]
  have et : k * |y^3-x^3| ≤ 3*(x^3+y^3) := by
    rw [← abs_of_nonneg hk0, ← abs_mul, abs_le] at h1 h2 ⊢
    constructor <;> linarith [show 0 ≤ y^3 by positivity]
  have h4 : k * |y-x| ≤ 3*(x+y) := by
    apply le_of_mul_le_mul_right _ (show 0 < y^2+x*y+x^2 by positivity)
    have fac : |y^3-x^3| = |y-x| * (y^2+x*y+x^2) := by
      rw [show y^3-x^3 = (y-x)*(y^2+x*y+x^2) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ y^2+x*y+x^2 by positivity)]
    rw [fac] at et
    linarith only [et, show 0 ≤ x*y*(x+y) by positivity]
  have h5 : |y-x| ≤ ε*x := by
    apply le_of_mul_le_mul_left _ (show 0 < k-3 by linarith)
    linarith only [h4, le_abs_self (y-x), mul_le_mul_of_nonneg_right hkε hp.le]
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h5

set_option maxHeartbeats 600000 in
private theorem telescope (E : ℕ → ℝ) (hne : ∀ n, 0 ≤ E n)
    (step : ∀ n ≥ 2, E (n-1-a n^2-1+1) + ((a n : ℝ)-a (n+1))^2 ≤ E (n+1))
    (k : ℝ) (hk : 1 ≤ k) (i : ℕ) :
    k * |3*(i:ℝ)-(a i:ℝ)^3| ≤ (a i:ℝ)^3 + 25*k^2*(E i + a i) + 6*k := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i ≤ 2
    · have h0 : a i = 0 := by interval_cases i <;> rfl
      have hi : (i:ℝ) ≤ 2 := by exact_mod_cast small
      rw [h0,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),sub_zero,abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg k) (hne i)]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hn : 2 ≤ n := by omega
    let j := n-1-a n^2-1+1
    have hj : j < n+1 := by unfold j; omega
    have prev := ih j hj
    let d := (a (n+1):ℝ)
    let u := (a n:ℝ)
    let L := ((n+1:ℕ):ℝ) - j
    have hd : d = (a j:ℝ)+1 := by
      dsimp only [d,j]
      exact_mod_cast back n hn
    have hL : L ≤ u^2 + 2 := by
      apply sub_le_iff_le_add.mpr
      dsimp only [u]
      exact_mod_cast (show n+1 ≤ a n^2+2+j by unfold j; omega)
    have low : u^2 ≤ L ∨ (d = 1 ∧ 0 ≤ L) := by
      by_cases h : j = 1
      · right
        have ha : a j = 0 := by rw [h]; rfl
        rw [ha,Nat.cast_zero,zero_add] at hd
        exact ⟨hd,sub_nonneg.mpr (by exact_mod_cast hj.le)⟩
      left
      apply le_sub_iff_add_le.mpr
      dsimp only [u]
      exact_mod_cast (show a n^2+j ≤ n+1 by unfold j at *; omega)
    have localBound := edge d u L k (by rw [hd]; simp) hk hL low
    rw [show d-1 = (a j:ℝ) by linarith] at localBound
    have he : E j + (u-d)^2 ≤ E (n+1) := step n hn
    have tri : |3*((n+1:ℕ):ℝ)-d^3| ≤
        |3*(j:ℝ)-(a j:ℝ)^3| + |3*L-(d^3-(a j:ℝ)^3)| := by
      rw [show 3*((n+1:ℕ):ℝ)-d^3 = (3*(j:ℝ)-(a j:ℝ)^3) +
          (3*L-(d^3-(a j:ℝ)^3)) by unfold L; ring]
      exact abs_add_le _ _
    change k * |3*((n+1:ℕ):ℝ)-d^3| ≤ d^3 + 25*k^2*(E (n+1) + d) + 6*k
    linarith only [prev, localBound, mul_le_mul_of_nonneg_left tri (show 0 ≤ k by linarith),
      mul_le_mul_of_nonneg_left he (sq_nonneg k), congrArg (fun z => k^2*z) hd]

/-- Squared downward jumps along a parent path cost at most a constant times depth squared. -/
def H1 : Prop :=
  ∃ (C : ℝ) (E : ℕ → ℝ), 0 ≤ C ∧ (∀ n, 0 ≤ E n ∧ E n ≤ C*(a n:ℝ)^2) ∧
    ∀ n ≥ 2, E (n-1-a n^2-1+1) + (max ((a n:ℝ)-a (n+1)) 0)^2 ≤ E (n+1)

/-- The corresponding path bound for upward jumps. -/
def H2 : Prop :=
  ∃ (C : ℝ) (E : ℕ → ℝ), 0 ≤ C ∧ (∀ n, 0 ≤ E n ∧ E n ≤ C*(a n:ℝ)^2) ∧
    ∀ n ≥ 2, E (n-1-a n^2-1+1) + (max ((a (n+1):ℝ)-a n) 0)^2 ≤ E (n+1)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a339929_R1.H2 := by
  rintro ⟨C,E,hC,hE,e⟩ ⟨D,F,hD,hF,f⟩ ε he
  let k := 4 + 6/ε
  have hk : 4 ≤ k := by unfold k; exact le_add_of_nonneg_right (by positivity)
  have hkε : 6 ≤ (k-3)*ε := by unfold k; field_simp; linarith
  let G := fun n => E n + F n
  have hg (n : ℕ) : 0 ≤ G n := add_nonneg (hE n).1 (hF n).1
  have hs (n : ℕ) (hn : 2 ≤ n) :
      G (n-1-a n^2-1+1) + ((a n : ℝ)-a (n+1))^2 ≤ G (n+1) := by
    have h := add_le_add (e n hn) (f n hn)
    unfold G
    rcases le_total (a n:ℝ) (a (n+1):ℝ) with l | l
    · rw [max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr l)] at h
      linarith
    · rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr l)] at h
      linarith
  obtain ⟨B,hB⟩ := exists_nat_gt (25*k^2*(C+D+1)+6*k)
  have big (i : ℕ) (hi : B ≤ a i) : 25*k^2*(C+D+1)+6*k ≤ a i :=
    hB.le.trans (by exact_mod_cast hi)
  have pos (i : ℕ) (hi : B ≤ a i) : 3*k ≤ a i := by
    linarith [big i hi, show 0 ≤ 25*k^2*(C+D+1) by positivity]
  have bound (i : ℕ) (hi : B ≤ a i) :
      k*|3*(i:ℝ)-(a i:ℝ)^3| ≤ 2*(a i:ℝ)^3 := by
    apply (telescope G hg hs k (by linarith) i).trans
    have h : 1 ≤ (a i:ℝ) := by linarith [pos i hi]
    have hsq : (a i:ℝ) ≤ (a i:ℝ)^2 := by nlinarith
    have hG : G i + a i ≤ (C+D+1)*(a i:ℝ)^2 := by
      unfold G
      linarith [(hE i).2, (hF i).2]
    linarith only [mul_le_mul_of_nonneg_left hG (sq_nonneg k),
      mul_le_mul_of_nonneg_right (big i hi) (sq_nonneg (a i:ℝ)),
      mul_le_mul_of_nonneg_left (h.trans hsq) (show 0 ≤ k by linarith)]
  refine ⟨B, fun n hn hn' => ?_⟩
  apply ratio _ _ (n:ℝ) k ε (by linarith [pos n hn]) (by linarith [pos (n+1) hn'])
    hk he hkε (pos n hn) (bound n hn)
  simpa only [Nat.cast_add,Nat.cast_one] using bound (n+1) hn'

end OMA.R_oeis_a339929_R1_H2_R2
