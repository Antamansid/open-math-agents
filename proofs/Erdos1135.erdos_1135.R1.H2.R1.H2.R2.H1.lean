import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2
import Mathlib
/-! An eight-term estimate for the reciprocal coefficients.
Given a maximum at j, the entry at i is bounded by the largest
power ratio at offset i-j that does not exceed 1. The table stores
these bounds in units of 1/31104, where 31104 = 2^7 * 3^5.
The resulting block bound sums with room for an incomplete block. -/
open Finset
namespace CrossingBlock

private def cap (i : ℕ) : ℕ :=
  [19683,13122,26244,17496,11664,23328,15552,31104,
    20736,13824,27648,18432,12288,24576,16384][i]?.getD 0

private lemma table (d t : Fin 8) :
    (2^d.val ≤ 3^t.val → 31104 * 2^d.val ≤ cap (7+d.val) * 3^t.val) ∧
    (3^t.val ≤ 2^d.val → 31104 * 3^t.val ≤ cap (7-d.val) * 2^d.val) := by
  revert d t
  decide +kernel

private lemma row (j : Fin 8) : ∑ i ∈ range 8, cap (i+7-j.val) ≤ 164992 := by
  revert j
  decide +kernel

variable (r : ℕ → ℚ) (pos : ∀ i, 0 < r i)
  (step : ∀ i, r (i+1) = 2*r i ∨ 3*r (i+1) = 2*r i)

include step in
private lemma ratio (i d : ℕ) :
    ∃ t : ℕ, t ≤ d ∧ r (i+d) * 3^t = r i * 2^d := by
  induction d with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ d ih =>
    obtain ⟨t,ht,eq⟩ := ih
    rcases step (i+d) with he|ho
    · exact ⟨t, by omega, by rw [Nat.add_succ, he, pow_succ]; linarith⟩
    · refine ⟨t+1, by omega, ?_⟩
      rw [Nat.add_succ, pow_succ, pow_succ]
      linarith only [eq, congrArg (fun z : ℚ => z*3^t) ho]

private lemma scaled {a b u v w : ℚ} (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) (hab : a ≤ b) (hb : b ≤ 1)
    (eq : a * v = b * u) (tab : u ≤ v → 31104*u ≤ w*v) :
    31104*a ≤ w := by
  have bu : b*u ≤ b*v := eq.symm.trans_le (mul_le_mul_of_nonneg_right hab hv.le)
  have uv := le_of_mul_le_mul_left bu (ha.trans_le hab)
  apply le_of_mul_le_mul_right _ hv
  calc
    31104*a*v = b*(31104*u) := by linear_combination 31104*eq
    _ ≤ 31104*u := mul_le_of_le_one_left (by positivity) hb
    _ ≤ w*v := tab uv

include pos step in
lemma block (l : ℕ) (bound : ∀ i < 8, r (l+i) ≤ 1) :
    243 * (∑ i ∈ range 8, r (l+i)) ≤ 1289 := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range 8) (fun i => r (l+i)) (by simp)
  have j8 := mem_range.mp hj
  have one (i : ℕ) (hi : i ∈ range 8) :
      31104*r (l+i) ≤ (cap (i+7-j) : ℚ) := by
    have i8 := mem_range.mp hi
    have mx := hmax i hi
    rcases le_total j i with h|h
    · obtain ⟨t,ht,eq⟩ := ratio r step (l+j) (i-j)
      rw [show l+j+(i-j) = l+i by omega] at eq
      have tab : 2^(i-j) ≤ (3:ℕ)^t → 31104*2^(i-j) ≤ cap (i+7-j)*3^t := by
        rw [show i+7-j = 7+(i-j) by omega]
        exact (table ⟨i-j,by omega⟩ ⟨t,by omega⟩).1
      exact scaled (pos _) (by positivity) (by positivity)
        mx (bound j j8) eq (by exact_mod_cast tab)
    · obtain ⟨t,ht,eq⟩ := ratio r step (l+i) (j-i)
      rw [show l+i+(j-i) = l+j by omega] at eq
      have tab : 3^t ≤ (2:ℕ)^(j-i) → 31104*3^t ≤ cap (i+7-j)*2^(j-i) := by
        rw [show i+7-j = 7-(j-i) by omega]
        exact (table ⟨j-i,by omega⟩ ⟨t,by omega⟩).2
      exact scaled (pos _) (by positivity) (by positivity)
        mx (bound j j8) eq.symm (by exact_mod_cast tab)
  have total := sum_le_sum one
  rw [← mul_sum] at total
  have capsum : (∑ i ∈ range 8, (cap (i+7-j) : ℚ)) ≤ 164992 := by
    exact_mod_cast (row ⟨j,j8⟩)
  linarith

include pos step in
lemma prefix_estimate (k : ℕ) (bound : ∀ i < k, r i ≤ 1) :
    1944 * (∑ i ∈ range k, r i) ≤ 1289*(k:ℚ) + 4585 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 8
    · have h : ∑ i ∈ range k, r i ≤ (k:ℚ) := by
        simpa using sum_le_sum (s := range k) (fun i hi => bound i (mem_range.mp hi))
      have h7 : (k : ℚ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
      linarith
    · obtain ⟨l,rfl⟩ : ∃ l, k = l+8 := ⟨k-8, by omega⟩
      have pre := ih l (by omega) (fun i hi => bound i (by omega))
      have last := block r pos step l (fun i hi => bound _ (by omega))
      rw [sum_range_add, Nat.cast_add, Nat.cast_ofNat]
      linarith

lemma affine (x : ℕ → ℕ) (s : ℕ → ℕ)
    (hs : ∀ i, s (i+1) = s i + x i % 2)
    (hx : ∀ i, 2 * x (i+1) = if x i % 2 = 1 then 3 * x i + 1 else x i)
    (hr : ∀ i, r i = 2^i / 3^(s i)) (i : ℕ) :
    (r (i+1) = 2*r i ∨ 3*r (i+1) = 2*r i) ∧
    r (i+1) * (4*(x (i+1):ℚ)+1) = r i * (4*(x i:ℚ)+1) + r i := by
  have E := hx i
  rcases Nat.mod_two_eq_zero_or_one (x i) with h|h
  · rw [if_neg (by omega)] at E
    have X : 2*(x (i+1):ℚ) = x i := by exact_mod_cast E
    have R : r (i+1) = 2*r i := by rw [hr,hr,hs,h,add_zero,pow_succ]; ring
    exact ⟨Or.inl R, by rw [R]; linear_combination 4*r i * X⟩
  · rw [if_pos h] at E
    have X : 2*(x (i+1):ℚ) = 3*x i+1 := by exact_mod_cast E
    have R : 3*r (i+1) = 2*r i := by rw [hr,hr,hs,h,pow_succ,pow_succ]; field_simp
    refine ⟨Or.inr R, ?_⟩
    linear_combination 2*r (i+1) * X + (2*(x i:ℚ)+1)*R

lemma budget (x s : ℕ → ℕ) (zero : s 0 = 0)
    (hs : ∀ i, s (i+1) = s i + x i % 2)
    (hx : ∀ i, 2 * x (i+1) = if x i % 2 = 1 then 3 * x i + 1 else x i)
    (k : ℕ) (hk : 4096 < k) (hc : 3 ^ s k < 2 ^ k) (hp : ∀ i < k, 2 ^ i ≤ 3 ^ s i) :
    2 ^ k * (6 * x k) < 3 ^ s k * (6 * x 0 + k) := by
  let v : ℕ → ℚ := fun i => 2^i / 3^(s i)
  have stepV := affine v x s hs hx (fun _ => rfl)
  have eq (j : ℕ) : v j * (4*(x j:ℚ)+1) = (4*(x 0:ℚ)+1) + ∑ i ∈ range j, v i := by
    induction j with
    | zero => simp [v, zero]
    | succ j ih => rw [(stepV j).2, ih, sum_range_succ, add_assoc]
  have pre := prefix_estimate v (fun i => by unfold v; positivity) (fun i => (stepV i).1) k
    (fun i hi => (div_le_one (by positivity : 0 < (3:ℚ)^s i)).mpr (by exact_mod_cast hp i hi))
  have vk : 1 < v k := (one_lt_div (by positivity : 0 < (3:ℚ)^s k)).mpr (by exact_mod_cast hc)
  have size : (4096:ℚ) < k := by exact_mod_cast hk
  have upper : v k * (6*(x k:ℚ)) < 6*(x 0:ℚ) + k := by
    linarith only [pre,eq k,vk,size]
  unfold v at upper
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm _ ((3:ℚ)^s k)] at upper
  exact_mod_cast upper

end CrossingBlock

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2.H1 := by
  exact CrossingBlock.budget
