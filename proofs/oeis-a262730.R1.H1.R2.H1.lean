import OMAReductions.R_oeis_a262730_R1_H1_R2
import Mathlib
/-!
A short window for sums of prime counts at cubes, A262730.
For every sufficiently large integer p, the greedy construction produces
many distinct x with deficit strictly less than p. No primality of p is
needed for this estimate.
-/
namespace CubeWindow

-- Credit: @Deldor14, Green62.green_62.R1.H2.R1 in PR 276191.
theorem count_bits (p b : ℕ) (hp : 2≤p) (hb : p+1≤2^b) :
    p ≤ (p.primeCounting+1)*b := by
  have logpos : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have base : 0<Real.log 2 := Real.log_pos (by norm_num)
  have u : Real.log ((p:ℝ)+1) ≤ (b:ℝ)*Real.log 2 := by
    have H := Real.log_le_log (by positivity : 0<(p:ℝ)+1) (show (p:ℝ)+1≤(2:ℝ)^b by exact_mod_cast hb)
    simpa only [Real.log_pow] using H
  have lp : Real.log (p:ℝ) ≤ (b:ℝ)*Real.log 2 :=
    (Real.log_le_log (by positivity) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))).trans u
  have c := (div_le_iff₀ logpos).mp (Chebyshev.pi_ge p)
  have r := mul_le_mul_of_nonneg_left lp (show (0:ℝ)≤(p.primeCounting:ℝ) by positivity)
  have out : (p:ℝ)*Real.log 2 ≤ (((p.primeCounting:ℝ)+1)*b)*Real.log 2 := by
    nlinarith only [c,r,u]
  exact_mod_cast le_of_mul_le_mul_right out base

lemma count_gap {a b : ℕ} (h : a ≤ b) :
    b.primeCounting ≤ a.primeCounting + (b-a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh : (b+1).primeCounting ≤ b.primeCounting + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
      split <;> omega
    omega

lemma slack (s : ℕ) (hs : 512 ≤ s) : 512*s^3 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    rw [pow_succ 2 s]
    have h : 4*(s+1) ≤ 5*s := by omega
    nlinarith only [Nat.pow_le_pow_left h 3, ih, Nat.zero_le (s^3)]

lemma boundLarge (s p : ℕ) (hs : 512 ≤ s) (hp : p < 64*(2^s)^6) :
    p^2 < ((s*(2^s)^4)^3).primeCounting := by
  let T := 2^s
  have ht : 2 ≤ T := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have big : 2 ≤ (s*T^4)^3 := by
    exact (show 2 ≤ s by omega).trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < T^4)).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have size : (s*T^4)^3 + 1 ≤ 2^(16*s) := by
    have hh : s*T^4 ≤ T^5 := (Nat.mul_le_mul_right _ (show s ≤ T from Nat.lt_two_pow_self.le)).trans
      (by rw [← pow_succ'])
    apply (Nat.succ_le_of_lt ((Nat.pow_le_pow_left hh 3).trans_lt _))
    rw [← pow_mul,show 5*3 = (15:ℕ) by decide, mul_comm 16 s,pow_mul]
    exact Nat.pow_lt_pow_right (by omega : 1 < T) (by decide)
  have he := count_bits _ _ big size
  by_contra! h
  change ((s*T^4)^3).primeCounting ≤ p^2 at h
  have hp' : p+1 ≤ 64*T^6 := hp
  have h1 : ((s*T^4)^3).primeCounting+1 ≤ 4096*T^12 := by
    nlinarith only [h, Nat.pow_le_pow_left hp' 2, Nat.zero_le p]
  have h2 : (4096:ℕ)*16*s < s^3 := by
    have ht' : 4096*16 < s^2 := by nlinarith
    nlinarith only [Nat.mul_lt_mul_of_pos_right ht' (by omega : 0 < s)]
  nlinarith only [he,Nat.mul_le_mul_right (16*s) h1,
    Nat.mul_lt_mul_of_pos_right h2 (by positivity : 0 < T^12)]


lemma halfScale (s : ℕ) (hs : 512 ≤ s) :
    2 * 2^(3*s-1) = (2^s)^3 := by
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 3*s),mul_comm 3 s,pow_mul]

lemma boundSmall (s : ℕ) (hs : 512 ≤ s) :
    3 * (2^s / (512*s^3)) * (s*(2^s)^4)^2 <
      ((2^(3*s-1))^3).primeCounting := by
  let T := 2^s
  let Y := 2^(3*s-1)
  let J := T/(512*s^3)
  have ht : 2 ≤ T := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : 2 ≤ Y := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hy' : 2*Y=T^3 := halfScale s hs
  have hj : 1 ≤ J := Nat.div_pos (slack s hs) (by positivity)
  have hj' : 512*s^3*J ≤ T := Nat.mul_div_le _ _
  have size : Y^3+1 ≤ 2^(10*s) := by
    apply Nat.succ_le_of_lt
    unfold Y
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have he := count_bits (Y^3) (10*s) (hy.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)) size
  change 3*J*(s*T^4)^2 < (Y^3).primeCounting
  by_contra! h
  have hh : 1 ≤ J*(s*T^4)^2 := Nat.mul_pos hj (by positivity)
  have h2 : (Y^3).primeCounting+1 ≤ 4*J*(s*T^4)^2 := by nlinarith only [h,hh]
  have h3 := Nat.mul_le_mul_right (T^8) hj'
  have h4 : 8*Y^3 = T^9 := by nlinarith only [congrArg (fun x : ℕ => x^3) hy']
  nlinarith only [he,Nat.mul_le_mul_right (10*s) h2,h3,h4,show 0 < T^9 by positivity]

lemma greedy {b X : ℕ} (h : b < (X^3).primeCounting) :
    let u := Nat.findGreatest (fun i => (i^3).primeCounting ≤ b) X
    1 ≤ u ∧ u < X ∧ (u^3).primeCounting ≤ b ∧ b < ((u+1)^3).primeCounting := by
  have hx : 1 ≤ X := by
    by_contra! he
    rw [show X=0 by omega] at h
    simp at h
  let P := fun u : ℕ => (u^3).primeCounting ≤ b
  let u := Nat.findGreatest P X
  have h1 : P 1 := by simp [P]
  have hu : 1 ≤ u := Nat.le_findGreatest hx h1
  have hb : (u^3).primeCounting ≤ b := Nat.findGreatest_spec hx h1
  have hu' : u < X := lt_of_le_of_ne (Nat.findGreatest_le _) (by
    intro he
    rw [he] at hb
    omega)
  exact ⟨hu,hu',hb,lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P)
    (show u < u+1 by omega) hu')⟩

lemma cubeGap {a b X : ℕ} (ha : a ≤ b) (hb : b ≤ X) :
    (b^3).primeCounting ≤ (a^3).primeCounting + 3*(b-a)*X^2 := by
  apply (count_gap (Nat.pow_le_pow_left ha 3)).trans
  apply Nat.add_le_add_left
  have h : b^3-a^3=(b-a)*(b^2+a*b+a^2) := by
    apply Nat.sub_eq_of_eq_add
    have := congrArg (fun x : ℕ => x * (b^2+a*b+a^2)) (Nat.sub_add_cancel ha)
    nlinarith only [this]
  rw [h]
  have h' := Nat.pow_le_pow_left (ha.trans hb) 2
  have h'' := Nat.pow_le_pow_left hb 2
  have h''' := Nat.mul_le_mul (ha.trans hb) hb
  have h4 : b^2 + a*b + a^2 ≤ 3*X^2 := by nlinarith only [h',h'',h''']
  nlinarith only [Nat.mul_le_mul_left (b-a) h4]


theorem window : ∀ s p : ℕ, 512 ≤ s → (2^s)^6 ≤ p → p < 64*(2^s)^6 →
    let J := 2^s/(512*s^3)
    let u := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2) (s*(2^s)^4)
    1 ≤ J ∧ ∀ j < J,
      let x := u-j
      let y := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2-(x^3).primeCounting) (2^(3*s-1))
      let a := (x^3).primeCounting + (y^3).primeCounting
      0 < x ∧ 0 < y ∧ a ≤ p^2 ∧ p^2 < a + (2^s)^6 := by
  intro s p hs hp hp' J u
  let T := 2^s
  let X := s*T^4
  let Y := 2^(3*s-1)
  have ht : 2 ≤ T := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hj : 1 ≤ J := Nat.div_pos (slack s hs) (by positivity)
  have hjt : J ≤ T := Nat.div_le_self _ _
  have hu : 1 ≤ u ∧ u < X ∧ (u^3).primeCounting ≤ p^2 ∧ p^2 < ((u+1)^3).primeCounting :=
    greedy (boundLarge s p hs hp')
  have hut : T ≤ u := by
    by_contra! h
    have hc := count_gap (show 0 ≤ (u+1)^3 by omega)
    rw [Nat.primeCounting_zero,zero_add,Nat.sub_zero] at hc
    have h1 := Nat.pow_le_pow_left (show u+1 ≤ T by omega) 3
    have h2 := Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 3 ≤ 6)
    have h3 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    change T^6 ≤ p at hp
    omega
  refine ⟨hj,?_⟩
  intro j hj' x y a
  have hx : 0 < x := by unfold x; omega
  have hxu : x ≤ u := Nat.sub_le _ _
  have h4 : (x^3).primeCounting ≤ p^2 :=
    (Nat.monotone_primeCounting (Nat.pow_le_pow_left hxu 3)).trans hu.2.2.1
  have hres : p^2-(x^3).primeCounting < (Y^3).primeCounting := by
    have h := cubeGap (show x ≤ u+1 by omega) (show u+1 ≤ X by omega)
    have h1 := Nat.mul_le_mul_right (X^2) (Nat.mul_le_mul_left 3
      (show u+1-x ≤ J by unfold x; omega))
    have h2 : 3*J*X^2 < (Y^3).primeCounting := boundSmall s hs
    omega
  have hy : 1 ≤ y ∧ y < Y ∧ (y^3).primeCounting ≤ p^2-(x^3).primeCounting ∧
      p^2-(x^3).primeCounting < ((y+1)^3).primeCounting := greedy hres
  have hgap := cubeGap (show y ≤ y+1 by omega) (show y+1 ≤ Y by omega)
  rw [Nat.add_sub_cancel_left,mul_one] at hgap
  have hb : 3*Y^2 < (2^s)^6 := by
    have hh : 2*Y = (2^s)^3 := halfScale s hs
    have he : (2^s)^6 = (2*Y)^2 := by rw [hh, ← pow_mul (2^s) 3 2]
    rw [he]
    have : 0 < Y := by omega
    nlinarith
  unfold a
  omega

end CubeWindow

theorem OMA.solution : OMA.R_oeis_a262730_R1_H1_R2.H1 := CubeWindow.window
