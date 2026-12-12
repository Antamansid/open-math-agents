import OMAReductions.R_oeis_a007618_R1

/-! Block traversal by decimal prefix sum.  The remaining recurrence only uses
natural numbers, decrement and composition in runs of ten. -/
namespace OMA.R_oeis_a007618_R1_H1_R2

/-- A traversal table independent of the actual prefix, giving an exact exit. -/
def H1 : Prop :=
  ∃ (T : ℕ → ℕ → ℕ → ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ),
    (∀ s x, T 0 s x = if x = 0 then s-1 else x-1) ∧
    (∀ b s x, T (b+1) s x = W b s x 10) ∧
    (∀ b s x, W b s x 0 = x) ∧
    (∀ b s x i, W b s x (i+1) = T b (s+i) (W b s x i)) ∧
    ∀ b t x : ℕ, 0 < t →
      ∃ j : ℕ, (fun n : ℕ => n + (Nat.digits 10 n).sum)^[j] ((10^t-1)*10^b+x) =
        10^(b+t) + T b (9*t) x

/-- Zero exits at widths arbitrarily large relative to the logarithm of the prefix sum. -/
def H2 : Prop :=
  ∀ (T : ℕ → ℕ → ℕ → ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ),
    (∀ s x, T 0 s x = if x = 0 then s-1 else x-1) →
    (∀ b s x, T (b+1) s x = W b s x 10) →
    (∀ b s x, W b s x 0 = x) →
    (∀ b s x i, W b s x (i+1) = T b (s+i) (W b s x i)) →
    ∀ m : ℕ, 0 < m → ∃ h t x : ℕ, 0 < h ∧ 0 < t ∧
      m*h+t ≤ 10^h ∧ x ≤ 10^h ∧ x % 3 ≠ 0 ∧ T (m*h) (9*t) x = 0

theorem main : H1 → H2 → OMA.R_oeis_a007618_R1.H1 := by
  rintro ⟨T,W,a,b,c,d,exit⟩ zeros deg hd bound
  let m := deg+bound+1
  obtain ⟨h,t,x,hh,ht,sz,small,nonzero,hit⟩ := zeros T W a b c d m (by unfold m; omega)
  obtain ⟨j,hj⟩ := exit (m*h) t x ht
  rw [hit,add_zero] at hj
  have large : 10 ≤ 10^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hh
  have gap : x + (m*h+t)^deg ≤ 10^(m*h) := by
    have u := Nat.pow_le_pow_left sz deg
    have v := Nat.pow_le_pow_right (by omega : 0 < 10^h) (show 1 ≤ deg from hd)
    rw [pow_one] at v
    have w := Nat.pow_le_pow_right (show 0 < 10^h by omega)
      (show deg+1 ≤ m by unfold m; omega)
    rw [show 10^(m*h) = (10^h)^m by rw [← pow_mul,mul_comm]]
    rw [pow_succ] at w
    have := Nat.mul_le_mul_left ((10^h)^deg) large
    omega
  have rem : 10^t % 3 = 1 := by
    clear * - t
    induction t with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
  have r : ((10^t-1)*10^(m*h)+x)%3 ≠ 0 := by
    rw [Nat.add_mod,Nat.mul_mod,show (10^t-1)%3 = 0 by omega,zero_mul,Nat.zero_mod,zero_add,
      Nat.mod_mod]
    exact nonzero
  have big : 10 ≤ 10^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) ht
  have l := Nat.le_mul_of_pos_right m hh
  have p := Nat.le_mul_of_pos_right (10^t-1) (show 0 < 10^(m*h) by positivity)
  refine ⟨m*h+t,by unfold m at *; omega,_,by omega,r,?_,j,hj⟩
  rw [max_eq_right (by omega),pow_add,mul_comm (10^(m*h)),Nat.sub_mul,one_mul]
  have := Nat.mul_le_mul_right (10^(m*h)) (show 1 ≤ 10^t by omega)
  rw [one_mul] at this
  omega

end OMA.R_oeis_a007618_R1_H1_R2
