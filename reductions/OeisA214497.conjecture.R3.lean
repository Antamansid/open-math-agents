import FormalConjectures.OEIS.«214497»
import Mathlib

/-! A sparse sufficient condition for A214497. The first 50508
exponents and four individual historical pairs give the base interval.
After that we need just one suitably small midpoint per doubling of the
exponent, allowing any further excess divisibility by two.
Records from https://pzktupel.de/KTHIST/kt002.php
-/
namespace OMA.R_OeisA214497_conjecture_R3

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 50508 → (OeisA214497.a n).isSome

def H2 : Prop :=
  ∀ t h : ℕ,
    ((t=118987 ∧ h=598899) ∨ (t=266668 ∧ h=201926367) ∨
     (t=666669 ∧ h=3756801695685) ∨ (t=1290000 ∧ h=2996863034895)) →
    (h*2^t-1).Prime ∧ (h*2^t+1).Prime

/-- Only indices m = 1290000 times a power of two.
The cofactor can be as large as six times (3/2)^m. -/
def H3 : Prop :=
  ∀ i : ℕ, ∃ h : ℕ, let m := 1290000*2^i
    h * 2^m ≤ 6 * 3^m ∧ (h*2^(m+m)-1).Prime ∧ (h*2^(m+m)+1).Prime

theorem large (h t m : ℕ) (hh : h ≤ 2^48) (ht : t+48 ≤ 31*(m/12)) :
    h * 2^t ≤ 6^m := by
  calc
    _ ≤ 2^48 * 2^t := Nat.mul_le_mul_right _ hh
    _ = 2^(t+48) := by rw [Nat.add_comm t,pow_add]
    _ ≤ 2^(31*(m/12)) := Nat.pow_le_pow_right (by decide) ht
    _ = (2^31)^(m/12) := pow_mul _ _ _
    _ ≤ (6^12)^(m/12) := Nat.pow_le_pow_left (by decide) _
    _ = 6^(12*(m/12)) := (pow_mul _ _ _).symm
    _ ≤ 6^m := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)


lemma witness {n t h : ℕ} (ht : n ≤ t) (hb : h*2^t ≤ 6^n)
    (pair : (h*2^t-1).Prime ∧ (h*2^t+1).Prime) : (OeisA214497.a n).isSome := by
  obtain ⟨hl,hr⟩ := pair
  obtain ⟨m,hm⟩ : 2^n ∣ h*2^t := (Nat.pow_dvd_pow _ ht).trans (dvd_mul_left _ _)
  have hp := hl.two_le
  have hpos : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < 2^n*m)
  have hle : m ≤ 3^n := by
    rw [hm,show (6:ℕ) = 2*3 by decide,mul_pow] at hb
    exact Nat.le_of_mul_le_mul_left hb (by positivity)
  have hx : (3^n-(3^n-m))*2^n = h*2^t := by rw [Nat.sub_sub_self hle,mul_comm,← hm]
  unfold OeisA214497.a
  apply List.find?_isSome.mpr
  refine ⟨3^n-m,List.mem_range.mpr (by omega),?_⟩
  simp only [hx,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hl,hr⟩

theorem main : H1 → H2 → H3 → type_of% @OeisA214497.conjecture := by
  intro small historical tail n hn
  by_cases h : n ≤ 50508
  · exact small n hn h
  have base : n ≤ 1290000 → (OeisA214497.a n).isSome := by
    intro bound
    have row (m t h : ℕ) (lo : m ≤ n) (hi : n ≤ t) (ha : h ≤ 2^48)
        (hb : t+48 ≤ 31*(m/12))
        (hc : (t=118987 ∧ h=598899) ∨ (t=266668 ∧ h=201926367) ∨
            (t=666669 ∧ h=3756801695685) ∨ (t=1290000 ∧ h=2996863034895)) :=
      witness hi ((large h t m ha hb).trans (Nat.pow_le_pow_right (by decide) lo))
        (historical t h hc)
    by_cases h₁ : n ≤ 118987
    · exact row 50509 118987 598899 (by omega) h₁ (by decide) (by decide) (by decide)
    by_cases h₂ : n ≤ 266668
    · exact row 118988 266668 201926367 (by omega) h₂ (by decide) (by decide) (by decide)
    by_cases h₃ : n ≤ 666669
    · exact row 266669 666669 3756801695685 (by omega) h₃ (by decide) (by decide) (by decide)
    exact row 666670 1290000 2996863034895 (by omega) bound (by decide) (by decide) (by decide)
  have cover (i : ℕ) : n ≤ 1290000*2^i → (OeisA214497.a n).isSome := by
    induction i with
    | zero => simpa only [pow_zero,mul_one] using base
    | succ i ih =>
      intro hi
      let m := 1290000*2^i
      by_cases le : n ≤ m
      · exact ih le
      obtain ⟨x,hx⟩ := tail i
      change x*2^m ≤ 6*3^m ∧ (x*2^(m+m)-1).Prime ∧ (x*2^(m+m)+1).Prime at hx
      rw [pow_succ,← mul_assoc,mul_two] at hi
      refine witness hi ?_ hx.2
      change x*2^(m+m) ≤ _
      calc
        _ = (x*2^m)*2^m := by rw [pow_add,mul_assoc]
        _ ≤ (6*3^m)*2^m := Nat.mul_le_mul_right _ hx.1
        _ = 6^(m+1) := by rw [mul_assoc, ← mul_pow,show (3:ℕ)*2=6 by decide,pow_succ']
        _ ≤ 6^n := Nat.pow_le_pow_right (by decide) (by omega)
  exact cover n ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide)))

end OMA.R_OeisA214497_conjecture_R3
