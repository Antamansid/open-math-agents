import OMAReductions.R_oeis_a039508_R1_H2_R2_H2_R1

import Mathlib

open OMA.S_oeis_a039508 Finset Function
namespace ShortCheck
def classes : List ℕ := [235,251,259,263,267,283,299,315,323,347,355,379,387,391,427,443]
def goal (x y : ℕ) := decide (y<x) || y==1 || y==5 || y==19 || y==23 || y==187 || y==347
def walk (x : ℕ) : ℕ → ℕ → Bool
  | 0,y => goal x y
  | j+1,y => goal x y || walk x j (T y)


def data : ℕ := 0x510055001b001c00510053001b001d19a1199c00510055001b001c001b001f00510052088b088600510055001b001c001b001a001b001d02d902d40009000a001b001c001b001a0051004d02d902d402d902ad001b001c001b001f001b001d02d902a7001b001900f300e3001b001f00f300dd00f300ee001b00190009000b005100490009000800f300da001b001900f300d4005100490009000800f300ee0051004600f300d4005100490009000800f300d00009000a001b0017001b001f00f300d300f300d002d9025d001b001700f300c700f300d30051004c0009000a02d9024a00f300c7005100430051004c00f300be001b0017000900070009000d00f300c1005100410051004000090007088b066700f300c100510041001b001700f300b800f300b5001b0016005100410051003b0009000700f300b50051004c001b00140051003b02d9020500f300b5088b05e3001b0014000300020009000700f300a600510038005100370003000200510035001b0013005100380009000a02d901e10051003a005100340051003802d901c702d901e10051003a001b001302d901c60051003200f3009d0051003a00f30092001b00160051003200030002001b001000f3009202d901a80051003200f30089001b0010001b0013001b0016088b04ba00f3008900f3008b001b001302d90185000900050051003100030004001b000e0051002e00f3008200510031088b0443001b000e0051002e00090005001b000d02d9016a001b000e0051002e005100280051003100f30077001b0013000900040051002800f3007000f3007700f3006a00090004000900050051003100f300680051002502d9013f0009000502d9012d0051002600510025001b001600f30064001b000d02d901240051002502d9011200f30064001b000d0051002600f3005b02d90112001b000a001b000d0051001c000300010051001f000900050051001d0051001c088b02d40051001f005100190051001d001b000b0003000100f3004900510019001b0008001b000b02d900d00051001f001b000a000300020051001700f3004c001b0007001b000a02d900b50051001700f3004c0051001f0051001402d900b50009000200f3004c00f3003a001b000a00510013001b000b0051001600f3003a00f300320051001302d900890051001600090004001b000a0051000e00f3003100f3002e0009000400f300280051001300f300310003000100f30026001b000500f3002500f30031088b011200f30026001b00050051001300f3001d00f3001f0051000b001b000502d9004c0009000200f3001f000900040051000a02d9004c00f3001300f3001f02d900310051000a000900010009000202d9002602d900310051000500090001088b004c001b0004001b000200010000
def add8 (i : ℕ) := (data >>> (32*i)) % 65536
def mul8 (i : ℕ) := (data >>> (32*i+16)) % 65536
def jump (x : ℕ) := add8 (x%256) + mul8 (x%256)*(x/256)
def test (x : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (y<x)
  | j+1,y => decide (y<x) || test x j (jump y)

def batch (s : ℕ) := (List.range' s 256).all fun q =>
  classes.all fun r =>
    let x := 1024*q+r
    test x 22 x || walk x 352 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert : batch 0 = true ∧
  batch 256 = true ∧
  batch 512 = true ∧
  batch 768 = true ∧
  batch 1024 = true ∧
  batch 1280 = true ∧
  batch 1536 = true ∧
  batch 1792 = true ∧
  batch 2048 = true ∧
  batch 2304 = true ∧
  batch 2560 = true ∧
  batch 2816 = true ∧
  batch 3072 = true ∧
  batch 3328 = true ∧
  batch 3584 = true ∧
  batch 3840 = true := by
  repeat' apply And.intro
  all_goals decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/718f646b877514e260b55f139c8bf2132c732dfd/proofs/CollatzConjecture.collatz_conjecture.R3.H1.R2.H1.lean#L10-L58 (via LTS Wiki)
-- Reworked for multiplicative weights 708 and 1225 in place of 1 and 2.
def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 5) / 2
private theorem lift_step (a x : ℕ) : step (a + 2 * x) =
    step a + (if a % 2 = 0 then 1 else 3) * x := by
  unfold step
  by_cases h : a % 2 = 0 <;> simp [Nat.add_mod, h] <;> omega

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
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem table : ∀ i : Fin 256, step^[8] i.val = add8 i.val ∧
    step^[8] (i.val+256) = add8 i.val + mul8 i.val := by decide +kernel

theorem jump_eq (x : ℕ) : jump x = step^[8] x := by
  let r := x%256
  obtain ⟨c,_,he⟩ := affine 8 r
  have ht := table ⟨r,by unfold r; omega⟩
  have h0 : step^[8] r = add8 r := ht.1
  have h1 : step^[8] (r+256) = add8 r + mul8 r := ht.2
  have hv := he 1
  rw [h0,mul_one,show (2:ℕ)^8 = 256 by decide,h1] at hv
  have eq := he (x/256)
  rw [show r+2^8*(x/256)=x by unfold r; omega,h0,show c=mul8 r by omega] at eq
  exact eq.symm

theorem realization (k x : ℕ) : ∃ t ≤ 2*k, T^[t] x = step^[k] x := by
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    have hstep : ∃ t ≤ 2, T^[t] x = step x := by
      by_cases h : x%2 = 0
      · exact ⟨1,by decide,show T x = step x by simp [T,step,h]⟩
      · exact ⟨2,by decide,show T (T x) = step x by simp [T,step,h,show (3*x+5)%2=0 by omega]⟩
    obtain ⟨t,ht,he⟩ := hstep
    obtain ⟨j,hj,h⟩ := ih (step x)
    exact ⟨j+t,by omega,by rw [iterate_add_apply,he,h,iterate_succ_apply]⟩

theorem fast_sound (j x y : ℕ) (h : test x j y = true) :
    ∃ t ≤ 16*j, T^[t] y < x := by
  induction j generalizing y with
  | zero => exact ⟨0,le_rfl,of_decide_eq_true h⟩
  | succ j ih =>
    rw [test,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with lt|ok
    · exact ⟨0,by omega,lt⟩
    obtain ⟨t,ht,e⟩ := ih _ ok
    obtain ⟨s,hs,g⟩ := realization 8 y
    rw [← jump_eq] at g
    exact ⟨t+s,by omega,by rw [iterate_add_apply,g];exact e⟩
theorem raw (j x y : ℕ) (h : walk x j y = true) :
    ∃ t ≤ j, T^[t] y < x ∨ T^[t] y ∈ ({1,5,19,23,187,347} : Finset ℕ) := by
  have stop (u : ℕ) (hu : goal x u = true) :
      u < x ∨ u ∈ ({1,5,19,23,187,347} : Finset ℕ) := by
    simp [goal] at hu
    simp;tauto
  induction j generalizing y with
  | zero => exact ⟨0,le_rfl,stop y h⟩
  | succ j ih =>
    rw [walk,Bool.or_eq_true] at h
    rcases h with done'|ok
    · exact ⟨0,by omega,stop y done'⟩
    obtain ⟨i,hi,e⟩ := ih _ ok
    exact ⟨i+1,by omega,by simpa only [iterate_succ_apply] using e⟩

theorem batch_for (q : ℕ) (hi : q < 4096) : ∃ s, s ≤ q ∧ q < s+256 ∧ batch s = true := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15⟩ := cert
  by_cases h0 : q < 256
  · exact ⟨_,by omega,by omega,b0⟩
  by_cases h1 : q < 512
  · exact ⟨_,by omega,by omega,b1⟩
  by_cases h2 : q < 768
  · exact ⟨_,by omega,by omega,b2⟩
  by_cases h3 : q < 1024
  · exact ⟨_,by omega,by omega,b3⟩
  by_cases h4 : q < 1280
  · exact ⟨_,by omega,by omega,b4⟩
  by_cases h5 : q < 1536
  · exact ⟨_,by omega,by omega,b5⟩
  by_cases h6 : q < 1792
  · exact ⟨_,by omega,by omega,b6⟩
  by_cases h7 : q < 2048
  · exact ⟨_,by omega,by omega,b7⟩
  by_cases h8 : q < 2304
  · exact ⟨_,by omega,by omega,b8⟩
  by_cases h9 : q < 2560
  · exact ⟨_,by omega,by omega,b9⟩
  by_cases h10 : q < 2816
  · exact ⟨_,by omega,by omega,b10⟩
  by_cases h11 : q < 3072
  · exact ⟨_,by omega,by omega,b11⟩
  by_cases h12 : q < 3328
  · exact ⟨_,by omega,by omega,b12⟩
  by_cases h13 : q < 3584
  · exact ⟨_,by omega,by omega,b13⟩
  by_cases h14 : q < 3840
  · exact ⟨_,by omega,by omega,b14⟩
  by_cases h15 : q < 4096
  · exact ⟨_,by omega,by omega,b15⟩
  omega

set_option maxHeartbeats 6000000 in
theorem finite : ∀ x : ℕ, 1 ≤ x → x ≤ 4194304 → x % 1024 ∈ ({235,251,259,263,267,283,299,315,323,347,355,379,387,391,427,443} : Finset ℕ) →
    ∃ i ≤ 352, T^[i] x < x ∨ T^[i] x ∈ ({1,5,19,23,187,347} : Finset ℕ) := by
  intro x hx hu hr
  have hr' : x%1024 ∈ classes := by simpa [classes] using hr
  have low : 0 < x%1024 := by
    by_contra! h
    rw [show x%1024=0 by omega] at hr'
    exact (by decide : 0 ∉ classes) hr'
  obtain ⟨s,lo,hi,hb⟩ := batch_for (x/1024) (by omega)
  have cut := List.all_eq_true.mp hb (x/1024) (List.mem_range'.mpr ⟨x/1024-s,by omega,by omega⟩)
  have h := List.all_eq_true.mp cut _ hr'
  change (test _ 22 _ || walk _ 352 _) = true at h
  rw [Nat.div_add_mod,Bool.or_eq_true] at h
  rcases h with a|b
  · obtain ⟨i,hi,e⟩ := fast_sound _ _ _ a
    exact ⟨i,hi,Or.inl e⟩
  exact raw _ _ _ b
end ShortCheck

theorem OMA.solution : OMA.R_oeis_a039508_R1_H2_R2_H2_R1.H1 := ShortCheck.finite
