import OMAReductions.R_Brocard_brocard_conjecture_R2_H2_R2

import Mathlib

/-! A prime sieve and a bit-clearing certificate for interval counts. -/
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

def many : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => x != 0 && many k (x &&& (x-1))

def stop (p : ℕ) := if grid.testBit (p+2) then p+2 else min (p+4) 1024
def cut (p : ℕ) := (grid >>> (p^2+1)) &&& ((1 <<< ((stop p)^2-(p^2+1)))-1)
def valid (p : ℕ) := !(grid.testBit p) || many (if 179 ≤ p then 75 else 20) (cut p)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked : (List.range 982).all (fun i => valid (40+i)) = true := by decide +kernel

open Finset

def support (L x : ℕ) := (range L).filter (fun i => x.testBit i = true)

theorem weight (k x L : ℕ) (u : x < 2^L) (h : many k x = true) :
    k ≤ (support L x).card := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [many,Bool.and_eq_true,bne_iff_ne] at h
    let t := x &&& (x-1)
    have lt : t < x := Nat.and_le_right.trans_lt (by omega)
    have sub : support L t ⊂ support L x := by
      constructor
      · intro i hi
        obtain ⟨le,E⟩ := mem_filter.mp hi
        rw [show t = x &&& (x-1) by rfl,Nat.testBit_and,Bool.and_eq_true] at E
        exact mem_filter.mpr ⟨le,E.1⟩
      intro back
      apply lt.ne
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < L
      · by_cases e : x.testBit i = true
        · exact ((mem_filter.mp (back (mem_filter.mpr ⟨mem_range.mpr hi,e⟩))).2.trans e.symm)
        simp [t,Nat.testBit_and,e]
      have Z : x < 2^i := lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow Z,Nat.testBit_lt_two_pow (lt.trans Z)]
    exact Nat.succ_le_of_lt ((ih t (lt.trans u) h.2).trans_lt (card_lt_card sub))

theorem finite : ∀ p q : ℕ, 40 ≤ p → p ≤ 1021 → p.Prime → q.Prime → p < q →
    (if 179 ≤ p then 75 else 20) ≤ ((Finset.Ioo (p^2) (q^2)).filter Nat.Prime).card := by
  intro p q low high hp hq lt
  have B := List.all_eq_true.mp checked (p-40) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,valid,(hit _ (by omega : p ≤ 1048575)).mpr hp] at B
  simp only [Bool.not_true,Bool.false_or] at B
  have gap : p+2 ≤ q := by
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  have limits : stop p ≤ q ∧ stop p ≤ 1024 := by
    unfold stop
    split
    · omega
    next h =>
      have : p+2 ≠ q := by
        intro E
        exact h ((hit _ (by omega : p+2 ≤ 1048575)).mpr (by rwa [E]))
      have := hp.eq_two_or_odd
      have := hq.eq_two_or_odd
      omega
  let L := (stop p)^2-(p^2+1)
  have size : cut p < 2^L := by
    unfold cut
    refine Nat.and_le_right.trans_lt ?_
    rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.sub_lt (by positivity) (by decide)
  refine (weight _ _ L size B).trans ?_
  apply card_le_card_of_injOn (fun i => p^2+1+i)
  · intro i hi
    obtain ⟨l,h⟩ := mem_filter.mp hi
    have := mem_range.mp l
    unfold L at this
    have V := Nat.pow_le_pow_left limits.1 2
    have W := Nat.pow_le_pow_left limits.2 2
    simp only [cut,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
    change p^2+1+i ∈ (Ioo (p^2) (q^2)).filter Nat.Prime
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,(hit _ (by omega)).mp h.1⟩
  exact fun _ _ _ _ e => Nat.add_left_cancel e

end PrimeGrid

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R2_H2_R2.H1 := PrimeGrid.finite
