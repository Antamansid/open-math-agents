import OMAReductions.R_oeis_a306614_R1_H2_R1

/-! A kernel-checked sumset of four types of squares.
Build the unrestricted square mask as a binary tree of blocks with
relative offsets. The remaining three additions shift by exact
integer values, including those from negative parameters. -/

namespace QuadCover

/-- Offsets of squares of 2^k consecutive integers, relative to a². -/
def sqMask : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, a =>
    let b := a + 2^k
    sqMask k a ||| (sqMask k b <<< (b^2-a^2))

def poly (m x : ℤ) := (x*(m*x+1)/2)^2

/-- Shift the old mask by each value of the next summand. -/
def addBand (s : ℕ) (m x : ℤ) : ℕ → ℕ
  | 0 => s <<< (poly m x).toNat
  | k+1 => addBand s m x k ||| (s <<< (poly m (x+(k:ℤ)+1)).toNat)

def byEight : ℕ → ℕ
  | 0 => 1
  | t+1 => byEight t ||| (byEight t <<< (8*2^t))

def cover (k a b c : ℕ) :=
  let s := sqMask k 1 <<< 1
  let t := addBand s 1 0 a
  let u := addBand t 3 (-(b:ℤ)) (2*b)
  addBand u 5 (-(c:ℤ)) (2*c)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem certified :
    (cover 12 70 35 28 ||| byEight 21) % (2^16777216) = 2^16777216-1 := by decide +kernel

lemma sqMask_ok (k a n : ℕ) (h : (sqMask k a).testBit n = true) :
    ∃ w : ℕ, a ≤ w ∧ n + a^2 = w^2 := by
  induction k generalizing a n with
  | zero =>
    change ((1:ℕ).testBit n) = true at h
    have hh := Nat.testBit_two_pow (n:=0) (m:=n)
    rw [pow_zero,h,eq_comm,decide_eq_true_eq] at hh
    exact ⟨a,le_rfl,by rw [← hh,zero_add]⟩
  | succ k ih =>
    simp only [sqMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hl,hr⟩
    · exact ih _ _ h
    · obtain ⟨w,hw,he⟩ := ih _ _ hr
      have := Nat.pow_le_pow_left (Nat.le_add_right a (2^k)) 2
      exact ⟨w,(Nat.le_add_right _ _).trans hw,by omega⟩

lemma shift_ok (s n : ℕ) (m x : ℤ)
    (h : (s <<< (poly m x).toNat).testBit n = true) :
    ∃ j : ℕ, s.testBit j = true ∧ (n:ℤ) = j + poly m x := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn : 0 ≤ poly m x := sq_nonneg _
  exact ⟨_,h.2,by omega⟩

lemma band_ok (s n : ℕ) (m x : ℤ) (k : ℕ)
    (h : (addBand s m x k).testBit n = true) :
    ∃ y : ℤ, x ≤ y ∧ ∃ j : ℕ, s.testBit j = true ∧ (n:ℤ) = j + poly m y := by
  induction k with
  | zero => exact ⟨x,le_rfl,shift_ok s n m x h⟩
  | succ k ih =>
    rw [addBand,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · exact ⟨x+k+1,by omega,shift_ok _ _ _ _ h⟩

lemma byEight_ok (t n : ℕ) (h : (byEight t).testBit n = true) : 8 ∣ n := by
  induction t generalizing n with
  | zero =>
    change ((1:ℕ).testBit n) = true at h
    have hh := Nat.testBit_two_pow (n:=0) (m:=n)
    rw [pow_zero,h,eq_comm,decide_eq_true_eq] at hh
    simp [← hh]
  | succ t ih =>
    rw [byEight,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hl,hr⟩
    · exact ih _ h
    · have := ih _ hr
      omega

lemma read_mask {s t B i : ℕ} (h : (s ||| t) % (2^B) = 2^B-1)
    (hi : i < B) : s.testBit i = true ∨ t.testBit i = true := by
  have he := congrArg (fun v : ℕ => v.testBit i) h
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at he
  exact he

theorem finite (n : ℕ) (hn : n < 16777216) (h8 : ¬ 8 ∣ n) :
    ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧ (n : ℤ) =
      w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 +
      (z * (5 * z + 1) / 2) ^ 2 := by
  have h := read_mask certified hn
  have hh := h.resolve_right fun he => h8 (byEight_ok _ _ he)
  unfold cover at hh
  obtain ⟨z,_,j,hj,hz⟩ := band_ok _ _ _ _ _ hh
  obtain ⟨y,_,i,hi,hy⟩ := band_ok _ _ _ _ _ hj
  obtain ⟨x,hx,l,hl,he⟩ := band_ok _ _ _ _ _ hi
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hl
  obtain ⟨w,hw,hw'⟩ := sqMask_ok _ _ _ hl.2
  have hwe : (l:ℤ) = (w:ℤ)^2 := by exact_mod_cast (show l=w^2 by omega)
  refine ⟨w,x,y,z,by omega,hx,?_⟩
  rw [hz,hy,he,hwe]
  simp [poly]

end QuadCover

theorem OMA.solution : OMA.R_oeis_a306614_R1_H2_R1.H1 := QuadCover.finite
