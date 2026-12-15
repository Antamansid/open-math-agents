import OMAReductions.R_oeis_a356591_R1_H2_R1

open OMA.S_oeis_a356591
namespace GoldenCF
open Real
noncomputable def a := √goldenRatio
theorem basic : 1 < a ∧ a < 4/3 ∧ a^2 = goldenRatio := by
  have ht := Real.goldenRatio_sq
  have h := Real.one_lt_goldenRatio
  have he : a^2 = goldenRatio := Real.sq_sqrt goldenRatio_pos.le
  have hn : 0 ≤ a := Real.sqrt_nonneg _
  have hx : goldenRatio < 16/9 := by nlinarith
  exact ⟨by nlinarith,by nlinarith,he⟩

theorem irr (n : ℕ) : Irrational (xs n) := by
  induction n with
  | zero =>
    apply Irrational.of_pow 2
    change Irrational (a^2)
    rw [basic.2.2]
    exact goldenRatio_irrational
  | succ n ih =>
    rw [xs]
    apply Irrational.inv
    rintro ⟨t,ht⟩
    exact ih ⟨t+⌊xs n⌋,by push_cast;rw [ht,Int.fract_add_floor]⟩

theorem fp (n : ℕ) : 0 < Int.fract (xs n) := Int.fract_pos.mpr ((irr n).ne_int _)

theorem large (n : ℕ) : 1 < xs n := by
  cases n with
  | zero => exact basic.1
  | succ n =>
    rw [xs]
    exact (one_lt_inv₀ (fp n)).mpr (Int.fract_lt_one _)

theorem expand (n : ℕ) : (xs n - c n) * xs (n+1) = 1 := by
  have h : (c n : ℝ) = (⌊xs n⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith [large n]))
  rw [h,xs]
  exact mul_inv_cancel₀ (fp n).ne'

theorem c0 : c 0 = 1 := by
  have h : ⌊xs 0⌋ = 1 := Int.floor_eq_iff.mpr (by
    change (↑(1:ℤ):ℝ) ≤ a ∧ a < ↑(1:ℤ)+1
    norm_num
    constructor <;> linarith [basic.1,basic.2.1])
  simp [c,h]

theorem cp (n : ℕ) : 1 ≤ c n := by
  have h : (1:ℤ) ≤ ⌊xs n⌋ := Int.le_floor.mpr (by simpa using (large n).le)
  unfold c; omega

theorem c1 : 2 ≤ c 1 := by
  have h := expand 0
  rw [c0] at h
  change (a - ↑(1:ℕ)) * xs 1 = 1 at h
  push_cast at h
  have H : 2 < xs 1 := by nlinarith [basic.2.1,large 1]
  have h2 : (2:ℤ) ≤ ⌊xs 1⌋ := Int.le_floor.mpr (by simpa using H.le)
  unfold c; omega

theorem sizes (n : ℕ) :
    0 < q n ∧ q n ≤ p n ∧ p n ≤ 2*q n ∧ (n=0 → p n=1 ∧ q n=1) ∧ (0<n → 3 ≤ p n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [q,p,c0]
  | one => simp [q,p,c0]; have := c1; omega
  | more n h j =>
    rw [q,p]
    have h1 := Nat.mul_le_mul_left (c (n+2)) j.2.1
    have h2 := Nat.mul_le_mul_left (c (n+2)) j.2.2.1
    have h3 := Nat.le_mul_of_pos_left (p (n+1)) (cp (n+2))
    have h4 := j.2.2.2.2 (by omega)
    rw [← mul_assoc,mul_comm (c (n+2)) 2,mul_assoc] at h2
    omega
noncomputable def e (n : ℕ) := (q n : ℝ)*a-p n

theorem flip (n : ℕ) : e (n+1)*xs (n+2) = -e n := by
  induction n with
  | zero =>
    have H := expand 0
    rw [c0] at H
    change (a - ↑(1:ℕ))*xs 1=1 at H
    push_cast at H
    simp only [e,p,q,c0,Nat.cast_one,Nat.cast_add,Nat.cast_mul]
    linear_combination -(a-1)*(expand 1) + xs 2*H
  | succ n ih =>
    have he : e (n+2) = (c (n+2):ℝ)*e (n+1)+e n := by
      simp only [e,p,q,Nat.cast_add,Nat.cast_mul];ring
    rw [show n.succ+1=n+2 from rfl,he]
    change _ * xs (n+2+1) = -e (n+1)
    linear_combination -e (n+1)*(expand (n+2)) + xs (n+2+1)*ih

theorem determinant (n : ℕ) :
    e (n+1)*q n - e n*q (n+1) = (-1:ℝ)^(n+1) := by
  induction n with
  | zero => simp [e,p,q,c0];ring
  | succ n ih =>
    rw [show n.succ+1=n+2 from rfl]
    simp only [e,p,q,Nat.cast_add,Nat.cast_mul] at ih ⊢
    rw [pow_succ (-1:ℝ) (n+1)]
    linear_combination -ih

theorem err (n : ℕ) :
    ∃ B : ℝ, (q n : ℝ) < B ∧ e n*B=(-1:ℝ)^n := by
  cases n with
  | zero =>
    refine ⟨xs 1, by simpa [q] using large 1,?_⟩
    have H := expand 0
    rw [c0] at H
    simpa [e,p,q,c0,a,xs] using H
  | succ n =>
    refine ⟨q (n+1)*xs (n+2)+(q n:ℝ),?_,?_⟩
    · have hq : (0:ℝ) < q (n+1) := by exact_mod_cast (sizes (n+1)).1
      nlinarith [large (n+2),Nat.cast_nonneg (α:=ℝ) (q n)]
    · linear_combination (q (n+1):ℝ) * flip n + determinant n

theorem control (k : ℕ) :
    0 < q k ∧ ((p k=1 ∧ q k=1) ∨ 3 ≤ p k) ∧
    |(p k:ℝ)^2-goldenRatio*(q k:ℝ)^2| < 4 ∧
    (Odd k ↔ 0 < (p k:ℝ)^2-goldenRatio*(q k:ℝ)^2) := by
  obtain ⟨B,hB,he⟩ := err k
  obtain ⟨hq,hp,hle,h0,hk⟩ := sizes k
  have pq : (0:ℝ) < q k := by exact_mod_cast hq
  have bp := pq.trans hB
  have le : (p k:ℝ) ≤ 2*q k := by exact_mod_cast hle
  have y : 0 < (p k:ℝ)+q k*a := by nlinarith [basic.1,Nat.cast_nonneg (α:=ℝ) (p k)]
  have up : (p k:ℝ)+q k*a < 4*B := by nlinarith [basic.2.1]
  have prod : ((p k:ℝ)^2-goldenRatio*(q k:ℝ)^2)*B =
      -((-1:ℝ)^k)*((p k:ℝ)+q k*a) := by
    rw [← he,← basic.2.2]
    unfold e
    ring
  refine ⟨hq,by omega,?_,?_⟩
  · have H := congrArg abs prod
    rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos bp,abs_of_pos y] at H
    exact lt_of_mul_lt_mul_right (H.trans_lt up) bp.le
  · rcases Nat.even_or_odd k with h|h
    · rw [h.neg_one_pow] at prod
      have neg : (p k:ℝ)^2-goldenRatio*(q k:ℝ)^2 < 0 := by
        apply neg_of_mul_neg_left _ bp.le
        linarith
      exact iff_of_false (Nat.not_odd_iff_even.mpr h) (not_lt.mpr neg.le)
    · rw [h.neg_one_pow] at prod
      exact iff_of_true h (pos_of_mul_pos_left (by linarith) bp.le)
end GoldenCF

theorem OMA.solution : OMA.R_oeis_a356591_R1_H2_R1.H1 := GoldenCF.control
