import OMAReductions.R_OeisA262880_conjecture_2_R3

import Mathlib
/-! Triangular numbers in a balanced bit tree and three bounded cubic shifts. -/
namespace CubeBits
open Nat
def tri : ℕ → ℕ → ℕ
  | 0,_ => 1
  | h+1,a =>
    let b := a+2^h
    tri h a ||| (tri h b <<< (triangular b - triangular a))

def shifts (v c : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => shifts v c k ||| (v <<< (c*(k+1)^3))

def mask := (1 <<< 8388608)-1
def firstGrid := shifts (tri 12 0) 2 161 &&& mask
def doubleGrid (b : ℕ) := shifts firstGrid b 140 &&& mask
def total (b c : ℕ) := shifts (doubleGrid b) c 4
theorem mono : Monotone triangular := by
  intro i j h
  unfold triangular
  gcongr

theorem tri_spec (h a i : ℕ) : (tri h a).testBit i = true ↔
    ∃ w, a ≤ w ∧ w < a + 2^h ∧ i + triangular a = triangular w := by
  induction h generalizing i a with
  | zero =>
    rw [tri, show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq,pow_zero]
    constructor
    · intro e; exact ⟨a,le_rfl,by omega,by omega⟩
    · rintro ⟨w,lo,hi,E⟩
      rw [show w=a by omega] at E
      omega
  | succ h ih =>
    let b := a + 2^h
    have le : triangular a ≤ triangular b := mono (Nat.le_add_right a _)
    rw [tri,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih,pow_succ]
    constructor
    · rintro (⟨w,l,u,e⟩ | ⟨lb,w,l,u,e⟩)
      · exact ⟨w,l,by omega,e⟩
      · unfold b at le
        exact ⟨w,by omega,by omega,by omega⟩
    rintro ⟨w,l,u,e⟩
    by_cases cut : w < a + 2^h
    · exact Or.inl ⟨w,l,cut,e⟩
    have H := mono (not_lt.mp cut)
    unfold b at le
    exact Or.inr ⟨by omega,w,by omega,by omega,by omega⟩

theorem shift_spec (v c k n : ℕ) : (shifts v c k).testBit n = true ↔
    ∃ j ≤ k, ∃ t, v.testBit t = true ∧ n = t+c*j^3 := by
  induction k with
  | zero => simp [shifts]
  | succ k ih =>
    rw [shifts,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,l,t,h,e⟩|⟨l,h⟩)
      · exact ⟨j,by omega,t,h,e⟩
      exact ⟨k+1,le_rfl,_,h,by omega⟩
    rintro ⟨j,l,t,h,e⟩
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · exact Or.inr ⟨by omega,by rwa [e,Nat.add_sub_cancel]⟩
    exact Or.inl ⟨j,by omega,t,h,e⟩
theorem mask_spec (i : ℕ) : mask.testBit i = true ↔ i < 8388608 := by
  rw [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem represented (b c k n : ℕ) (hb : 3 ≤ b) (hi : n < 8388608) :
    (shifts (doubleGrid b) c k).testBit n = true ↔
      ∃ w x y z : ℕ, z ≤ k ∧ n = triangular w + 2*x^3 + b*y^3 + c*z^3 := by
  simp only [doubleGrid,firstGrid,shift_spec,Nat.testBit_and,Bool.and_eq_true,mask_spec,
    tri_spec,show triangular 0 = 0 by rfl,Nat.add_zero,zero_add]
  constructor
  · rintro ⟨z,l,t,⟨⟨y,_,u,⟨⟨x,_,v,⟨w,_,_,e⟩,A⟩,_⟩,B⟩,_⟩,C⟩
    exact ⟨w,x,y,z,l,by omega⟩
  rintro ⟨w,x,y,z,l,e⟩
  have hw : w < 2^12 := by
    by_contra! h
    have := mono h
    have Z : 8388608 ≤ triangular (2^12) := by decide
    omega
  have hx : x ≤ 161 := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : 162 ≤ x) 3
    omega
  have hy : y ≤ 140 := by
    by_contra! h
    have := Nat.mul_le_mul hb (Nat.pow_le_pow_left (by omega : 141 ≤ y) 3)
    omega
  exact ⟨z,l,_,⟨⟨y,hy,_,⟨⟨x,hx,_,⟨w,by omega,hw,rfl⟩,rfl⟩,by omega⟩,rfl⟩,by omega⟩,e⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hit34 : total 3 4 &&& mask = mask ∧
    (shifts (doubleGrid 3) 4 3).testBit 343 = false := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hit36 : total 3 6 &&& mask = mask ∧
    (shifts (doubleGrid 3) 6 3).testBit 4822 = false := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hit48 : total 4 8 &&& mask = mask ∧
    (shifts (doubleGrid 4) 8 3).testBit 1516393 = false := by decide +kernel
theorem prefixRange : ∀ b c : ℕ, ((b=3 ∧ c=4) ∨ (b=3 ∧ c=6) ∨ (b=4 ∧ c=8)) →
    ∀ n : ℕ, n < 8388608 → ∃ w x y z : ℕ, z ≤ 4 ∧ n = Nat.triangular w + 2*x^3 + b*y^3 + c*z^3 := by
  intro b c pairs n hn
  have E : total b c &&& mask = mask := by
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hit34.1
    · exact hit36.1
    · exact hit48.1
  have H := congrArg (fun z : ℕ => z.testBit n) E
  have good := (mask_spec n).mpr hn
  simp only [Nat.testBit_and,good,Bool.and_true] at H
  exact (represented b c 4 n (by omega) hn).mp H

theorem obstruction (b c n : ℕ) (hb : 3 ≤ b) (hi : n < 8388608)
    (miss : (shifts (doubleGrid b) c 3).testBit n = false) :
    ¬ ∃ w x y z : ℕ, z ≤ 3 ∧ n = Nat.triangular w + 2*x^3 + b*y^3 + c*z^3 := by
  rw [← represented b c 3 n hb hi,miss]
  decide

theorem sharp34 : ¬ ∃ w x y z : ℕ, z ≤ 3 ∧ 343 = triangular w + 2*x^3 + 3*y^3 + 4*z^3 :=
  obstruction 3 4 343 (by decide) (by decide) hit34.2
theorem sharp36 : ¬ ∃ w x y z : ℕ, z ≤ 3 ∧ 4822 = triangular w + 2*x^3 + 3*y^3 + 6*z^3 :=
  obstruction 3 6 4822 (by decide) (by decide) hit36.2
theorem sharp48 : ¬ ∃ w x y z : ℕ, z ≤ 3 ∧ 1516393 = triangular w + 2*x^3 + 4*y^3 + 8*z^3 :=
  obstruction 4 8 1516393 (by decide) (by decide) hit48.2
end CubeBits

theorem OMA.solution : OMA.R_OeisA262880_conjecture_2_R3.H1 := CubeBits.prefixRange
