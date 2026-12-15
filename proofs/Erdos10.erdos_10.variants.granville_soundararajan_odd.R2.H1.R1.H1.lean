import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1

import Mathlib

/-!
Prime positions from a bit sieve. When k+2 was struck earlier we skip it.
Each pass takes the union of the input and all allowed translations.
Zero is a sentinel for an unused slot, so the positive exponents start at 1.
-/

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

def spread (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => spread s k ||| (s <<< (2^(k+1)))

def odds := geom 2 524288 <<< 1
def two := spread (spread grid 14) 14
def three := spread (spread (spread grid 8) 8) 8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checked : ((two &&& three) ||| 2) &&& odds = odds := by decide +kernel

def value (a : ℕ) := if a = 0 then 0 else 2^a

theorem shift (s k n : ℕ) :
    (spread s k).testBit n = true ↔
      ∃ a t : ℕ, a ≤ k ∧ s.testBit t = true ∧ t + value a = n := by
  induction k with
  | zero =>
    simp [spread,value]
  | succ k ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨a,t,h,u,v⟩|⟨h,u⟩)
      · exact ⟨a,t,by omega,u,v⟩
      exact ⟨k+1,_,le_rfl,u,by simp [value,h]⟩
    rintro ⟨a,t,h,u,v⟩
    by_cases ha : a = k+1
    · subst a
      simp only [value,Nat.succ_ne_zero,if_false] at v
      exact Or.inr ⟨by omega,by rwa [show n - 2^(k+1) = t by omega]⟩
    exact Or.inl ⟨a,t,by omega,u,v⟩

theorem both (n : ℕ) (odd : Odd n) (lo : 1 < n) (hi : n < 1048576) :
    two.testBit n = true ∧ three.testBit n = true := by
  have O : odds.testBit n = true := by
    obtain ⟨k, hk⟩ := odd
    rw [odds,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by decide)]
    omega
  have H := congrArg (fun x : ℕ => x.testBit n) checked
  have T : (2 : ℕ).testBit n = false := by
    rw [show (2 : ℕ) = 2^1 by decide,Nat.testBit_two_pow]
    simp [show 1 ≠ n by omega]
  simp only [Nat.testBit_and,Nat.testBit_or,O,T,Bool.or_false,Bool.and_true,Bool.and_eq_true] at H
  exact H

theorem finite : ∀ n : ℕ, Odd n → 1 < n → n < 1048576 →
    ∃ p a b : ℕ, p.Prime ∧ a ≤ 14 ∧ b ≤ 14 ∧
      p + (if a = 0 then 0 else 2^a) + (if b = 0 then 0 else 2^b) = n := by
  intro n odd lo hi
  obtain ⟨b,t,B,U,V⟩ := (shift _ 14 n).mp (both n odd lo hi).1
  obtain ⟨a,p,A,hp,W⟩ := (shift _ 14 t).mp U
  exact ⟨p,a,b,(hit p (by omega)).mp hp,A,B,by rw [← V,← W];rfl⟩

end PrimeGrid

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1.H1 := PrimeGrid.finite
