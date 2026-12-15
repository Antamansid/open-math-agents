import OMAReductions.R_itp_gaussian_interference_channel_R3_H2_R2

import Mathlib

/-! Integer separating inequalities and exponential message counts. -/
namespace GridConverse
theorem separate : ∀ S : Set (ℝ × ℝ), Convex ℝ S → (0,0) ∈ S →
    (∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
      ∀ y : ℝ × ℝ, 0 ≤ y.1 → 0 ≤ y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ S) →
    ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → (r,t) ∉ closure S →
    ∃ A B K : ℕ, (∀ x ∈ S, (A:ℝ)*x.1 + (B:ℝ)*x.2 ≤ K) ∧
      (K:ℝ)+2 ≤ (A:ℝ)*r + (B:ℝ)*t := by
  intro S conv zero down r t hr ht outside
  obtain ⟨f,c,cap,gap⟩ := geometric_hahn_banach_closed_point conv.closure isClosed_closure outside
  let a := f (1,0)
  let b := f (0,1)
  have lin (x y : ℝ) : f (x,y) = a*x + b*y := by
    have e : (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) := by ext <;> simp
    rw [e,map_add,map_smul,map_smul]
    simp only [a,b,smul_eq_mul,mul_comm]
  have pc := cap _ (subset_closure zero)
  rw [lin] at pc gap
  have hc : 0 ≤ c := by linarith
  let u := max 0 a
  let v := max 0 b
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have more : c < u*r+v*t := gap.trans_le (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
  have cut (w z : ℝ) (hz : 0 ≤ z) :
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ z ∧ w*y = max 0 w*z := by
    rcases le_total 0 w with h|h
    · exact ⟨z,hz,le_rfl,by rw [max_eq_right h]⟩
    exact ⟨0,le_rfl,hz,by rw [max_eq_left h];ring⟩
  let d := (r+t+4)/(u*r+v*t-c)
  have pos : 0 < d := div_pos (by linarith) (by linarith)
  have margin : d*(u*r+v*t-c) = r+t+4 := div_mul_cancel₀ _ (by linarith)
  refine ⟨⌊d*u⌋₊,⌊d*v⌋₊,⌈d*c⌉₊,?_,?_⟩
  · intro x hx
    obtain ⟨px,py,inside⟩ := down x hx
    obtain ⟨s,hs,l,E⟩ := cut a x.1 px
    obtain ⟨w,hw,k,F⟩ := cut b x.2 py
    have C := cap _ (subset_closure (inside (s,w) hs hw l k))
    rw [lin,E,F] at C
    change u*x.1 + v*x.2 < c at C
    calc
      _ ≤ d*u*x.1 + d*v*x.2 := add_le_add
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) px)
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) py)
      _ = d*(u*x.1+v*x.2) := by ring
      _ ≤ d*c := mul_le_mul_of_nonneg_left C.le pos.le
      _ ≤ _ := Nat.le_ceil _
  have U := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (d*u)).le hr
  have V := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (d*v)).le ht
  have K := Nat.ceil_lt_add_one (mul_nonneg pos.le hc)
  linarith

end GridConverse

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R3_H2_R2.H2 := GridConverse.separate
