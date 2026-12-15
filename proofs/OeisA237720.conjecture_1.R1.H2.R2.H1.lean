import OMAReductions.R_OeisA237720_conjecture_1_R1_H2_R2

import Mathlib

/-! A finite prime-gap certificate and two successive backward prime steps. -/
namespace PrimeGrid

def geom (d k : ℕ) : ℕ := ((1 <<< (d*k))-1) / ((1 <<< d)-1)

theorem step (d k : ℕ) (hd : 0 < d) :
    geom d (k+1) = (geom d k <<< d) + 1 := by
  have E (l : ℕ) : geom d l * (2^d-1) = 2^(d*l)-1 := by
    have H : 2^d - 1 ∣ 2^(d*l) - 1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    simp only [geom,Nat.shiftLeft_eq,one_mul]
    exact Nat.div_mul_cancel H
  have pos : 0 < 2^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [E, Nat.shiftLeft_eq,add_mul,one_mul,mul_right_comm, E,Nat.mul_succ,pow_add]
  have h : 0 < 2^(d*k) := by positivity
  rw [Nat.sub_mul,one_mul]
  have ht := Nat.le_mul_of_pos_left (2^d) h
  omega

theorem bit (d k i : ℕ) (hd : 0 < d) :
    (geom d k).testBit i = true ↔ d ∣ i ∧ i < d*k := by
  induction k generalizing i with
  | zero => simp [geom]
  | succ k ih =>
    rw [step _ _ hd,Nat.mul_succ]
    have div : 2 ∣ geom d k <<< d := by
      rw [Nat.shiftLeft_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
      simp;omega
    | succ i =>
      have he : ((geom d k <<< d)+1)/2 = (geom d k <<< d)/2 := by omega
      rw [Nat.testBit_add_one,he,← Nat.testBit_add_one,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ih]
      by_cases h : d ≤ i+1
      · rw [Nat.dvd_sub_iff_left h (dvd_refl _)]
        omega
      have nd := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (lt_of_not_ge h)
      simp [nd];omega

def multiples (d : ℕ) := geom (1*d) (1048575/d+1) <<< (2*d)
def strike : ℕ → ℕ
  | 0 => geom 1 2
  | k+1 => if (strike k).testBit (k+2) then strike k else strike k ||| multiples (k+2)

def grid := geom 1 1048576 ^^^ (geom 1 1048576 &&& strike 1023)

theorem multiple (d i : ℕ) (hd : 0 < d) (hi : i ≤ 1048575) :
    (multiples d).testBit (1*i) = true ↔ d ∣ i ∧ 2*d ≤ i := by
  rw [multiples,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by omega)]
  have hb : 1048575 < (1048575/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  rw [mul_comm _ d] at hb
  rw [mul_assoc]
  by_cases le : 2*d ≤ i
  · have eq : 1*i-2*d = 1*(i-2*d) := by omega
    rw [eq, Nat.mul_dvd_mul_iff_left (by decide : 0 < 1),
        Nat.dvd_sub_iff_left le (dvd_mul_left d 2)]
    omega
  omega

theorem struck (k i : ℕ) (hk : k ≤ 1023) (hi : i ≤ 1048575) :
    (strike k).testBit (1*i) = true ↔
      i < 2 ∨ ∃ d : ℕ, d.Prime ∧ d ≤ k+1 ∧ d ∣ i ∧ 2*d ≤ i := by
  induction k generalizing i with
  | zero =>
    rw [strike, bit _ _ _ (by decide)]
    simp only [dvd_mul_right,true_and]
    have no : ¬∃ d : ℕ, d.Prime ∧ d ≤ 0+1 ∧ d ∣ i ∧ 2*d ≤ i := by
      rintro ⟨d,a,b,_⟩; have := a.two_le; omega
    rw [or_iff_left no];omega
  | succ k ih =>
    have B : (strike k).testBit (k+2) = true ↔ ¬ (k+2).Prime := by
      by_cases small : k+2 ≤ 1048575
      · have E := ih _ (by omega) small
        rw [one_mul] at E
        rw [E]
        constructor
        · rintro (h|⟨d,a,_,c,e⟩) p
          · omega
          have := a.two_le
          have := (Nat.dvd_prime p).mp c
          omega
        intro np
        have h := Nat.minFac_prime (by omega : k+2 ≠ 1)
        have u := h.two_le
        have sq := Nat.minFac_sq_le_self (by omega) np
        exact .inr ⟨_,h,by nlinarith,Nat.minFac_dvd _,by nlinarith⟩
      omega
    by_cases prime : (k+2).Prime
    swap
    · rw [strike,if_pos (B.mpr prime),ih _ (by omega) hi]
      constructor
      · rintro (h|⟨d,a,b,c,e⟩)
        · exact .inl h
        exact .inr ⟨d,a,by omega,c,e⟩
      rintro (h|⟨d,a,b,c,e⟩)
      · exact .inl h
      have ne : d ≠ k+2 := by intro h; rw [h] at a; contradiction
      exact .inr ⟨d,a,by omega,c,e⟩
    rw [strike,if_neg (mt B.mp (not_not.mpr prime)),Nat.testBit_or,Bool.or_eq_true,ih _ (by omega) hi,multiple _ _ (by omega) hi]
    constructor
    · rintro ((h|⟨d,a,b,c,e⟩)|⟨c,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d,a,by omega,c,e⟩
      exact Or.inr ⟨k+2,prime,le_rfl,c,e⟩
    rintro (h|⟨d,a,b,c,e⟩)
    · exact Or.inl (Or.inl h)
    by_cases h : d=k+2
    · subst d; exact Or.inr ⟨c,e⟩
    exact Or.inl (Or.inr ⟨d,a,by omega,c,e⟩)

theorem hitAux (m : ℕ) (hm : 1023 = m) (i : ℕ) (hi : i ≤ 1048575) : (geom 1 1048576 ^^^ (geom 1 1048576 &&& strike m)).testBit (1*i) = true ↔ i.Prime := by
  have H := (bit 1 1048576 (1*i) (by decide)).mpr ⟨dvd_mul_right _ _,by omega⟩
  rw [Nat.testBit_xor,Nat.testBit_and,H]
  simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, struck m i (by omega) hi]
  constructor
  · intro hn
    have hi2 : 2 ≤ i := by by_contra! h; exact hn (.inl h)
    by_contra h
    let d := i.minFac
    have D : 2 ≤ d := (Nat.minFac_prime (by omega : i≠1)).two_le
    have sq : d^2 ≤ i := Nat.minFac_sq_le_self (by omega) h
    have le : d ≤ m+1 := by
      by_contra! H
      have := Nat.pow_le_pow_left (show 1025 ≤ d by omega) 2
      omega
    exact hn (.inr ⟨d,Nat.minFac_prime (by omega),le,Nat.minFac_dvd i,by nlinarith⟩)
  · intro hp
    rintro (h|⟨d,a,_,c,e⟩)
    · exact (not_lt_of_ge hp.two_le) h
    have := a.two_le
    have := (Nat.dvd_prime hp).mp c
    omega

set_option maxRecDepth 8192 in
theorem hit (i : ℕ) (hi : i ≤ 1048575) : grid.testBit i = true ↔ i.Prime := by
  have H := hitAux 1023 rfl i hi
  rw [one_mul i] at H
  unfold grid
  exact H

def window (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => s ||| (window s k <<< 1)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked : ((window grid 114 ||| ((1 <<< 115)-1)) &&& geom 1 1048576) =
    geom 1 1048576 := by decide +kernel

theorem windowHit (s k i : ℕ) :
    (window s k).testBit i = true → ∃ p, s.testBit p = true ∧ p ≤ i ∧ i < p + k := by
  induction k generalizing i with
  | zero => simp [window]
  | succ k ih =>
    rw [window,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    rintro (h|⟨lo,h⟩)
    · exact ⟨i,h,le_rfl,by omega⟩
    obtain ⟨p,hp,a,b⟩ := ih _ h
    exact ⟨p,hp,by omega,by omega⟩

theorem gap (i : ℕ) (lo : 115 ≤ i) (hi : i < 1048576) :
    ∃ p : ℕ, p.Prime ∧ p ≤ i ∧ i < p+114 := by
  have B := (bit 1 1048576 i (by decide)).mpr ⟨one_dvd _,by omega⟩
  have H := congrArg (fun x : ℕ => x.testBit i) checked
  have E : ((1 <<< 115)-1:ℕ).testBit i = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (by decide : (1 <<< 115)-1 < 2^115) (Nat.pow_le_pow_right (by decide) lo)
  simp only [Nat.testBit_and,Nat.testBit_or,B,E,Bool.or_false,Bool.and_true] at H
  obtain ⟨p,h,a,b⟩ := windowHit grid 114 i H
  exact ⟨p,(hit p (by omega)).mp h,a,b⟩

def small (i : ℕ) := (List.range 114).any (fun d =>
  let p := i-d
  grid.testBit p && decide ((i-p)^34 ≤ i^21) &&
    decide (63 ≤ i → 4*i ≤ 5*p ∧ 59 ≤ p))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem initial : (List.range 126).all (fun n => small (n+2)) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem middle : (window grid 20 ||| ((1 <<< 128)-1)) &&& geom 1 1024 = geom 1 1024 ∧
    (window grid 64 ||| ((1 <<< 1024)-1)) &&& geom 1 4096 = geom 1 4096 := by decide +kernel

theorem interval (l u k i : ℕ)
    (test : (window grid k ||| ((1 <<< l)-1)) &&& geom 1 u = geom 1 u)
    (hu : u ≤ 1048576) (lo : l ≤ i) (hi : i < u) :
    ∃ p, p.Prime ∧ p ≤ i ∧ i < p+k := by
  have B := (bit 1 u i (by decide)).mpr ⟨one_dvd _,by omega⟩
  have H := congrArg (fun x : ℕ => x.testBit i) test
  have E : ((1 <<< l)-1:ℕ).testBit i = false := by
    apply Nat.testBit_lt_two_pow
    rw [Nat.shiftLeft_eq,one_mul]
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) lo)
  simp only [Nat.testBit_and,Nat.testBit_or,B,E,Bool.or_false,Bool.and_true] at H
  obtain ⟨p,h,a,b⟩ := windowHit grid k i H
  exact ⟨p,(hit p (by omega)).mp h,a,b⟩

theorem certified : ∀ x : ℕ, 2 ≤ x → x < 1048576 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x-p)^34 ≤ x^21 ∧ x-p ≤ 113 ∧
      (63 ≤ x → 4*x ≤ 5*p ∧ 59 ≤ p) := by
  intro x lo hi
  by_cases a : x < 128
  · have H := List.all_eq_true.mp initial (x-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel lo] at H
    obtain ⟨d,hd,h⟩ := List.any_eq_true.mp H
    have := List.mem_range.mp hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x-d,(hit _ (by omega : x-d ≤ 1048575)).mp h.1.1,by omega,h.1.2,by omega,h.2⟩
  by_cases b : x < 1024
  · obtain ⟨p,P,u,v⟩ := interval _ _ _ x middle.1 (by decide) (by omega) b
    exact ⟨p,P,u,(Nat.pow_le_pow_left (show x-p ≤ 19 by omega) 34).trans
      ((by decide : 19^34 ≤ (128:ℕ)^21).trans (Nat.pow_le_pow_left (by omega) _)),by omega,by omega⟩
  by_cases c : x < 4096
  · obtain ⟨p,P,u,v⟩ := interval _ _ _ x middle.2 (by decide) (by omega) c
    exact ⟨p,P,u,(Nat.pow_le_pow_left (show x-p ≤ 63 by omega) 34).trans
      ((by decide : 63^34 ≤ (1024:ℕ)^21).trans (Nat.pow_le_pow_left (by omega) _)),by omega,by omega⟩
  obtain ⟨p,P,u,v⟩ := gap x (by omega) hi
  exact ⟨p,P,u,(Nat.pow_le_pow_left (show x-p ≤ 113 by omega) 34).trans
    ((by decide : 113^34 ≤ (4096:ℕ)^21).trans (Nat.pow_le_pow_left (by omega) _)),by omega,by omega⟩

end PrimeGrid

theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R1_H2_R2.H1 := PrimeGrid.certified
