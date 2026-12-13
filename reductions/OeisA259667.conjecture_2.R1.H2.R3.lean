import OMAReductions.R_OeisA259667_conjecture_2_R1
import Mathlib

/-! Sieve out residue classes attached to sums of three and five powers of three.
The positional bound improves on the conditional j+64 in Yi Yu, aiXiv:2612.02173. -/
namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R3

def H1 : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → 3^i+3^j+3^k ≠ 3 → 3^i+3^j+3^k ≠ 9 →
    ∀ n : ℕ, n ≡ 3^i+3^j+3^k-1 [MOD 2*3^(j+25)] →
      ∃ a ≤ j+25, 2^n/3^a%3 = 2

def H2 : Prop :=
  ∀ i j k l m : ℕ, i ≤ j → j ≤ k → k ≤ l → l ≤ m → i < k →
    ∀ n : ℕ, n ≡ 3^i+3^j+3^k+3^l+3^m-1 [MOD 2*3^(j+34)] →
      ∃ a ≤ j+34, 2^n/3^a%3 = 2

def H3 : Prop :=
  ∀ n : ℕ, 3^45 < n →
    (∀ i j k : ℕ, i ≤ j → j ≤ k → 3^i+3^j+3^k ≠ 3 → 3^i+3^j+3^k ≠ 9 →
      ¬ 2*n ≡ 3^i+3^j+3^k-1 [MOD 2*3^(j+25)]) →
    (∀ i j k l m : ℕ, i ≤ j → j ≤ k → k ≤ l → l ≤ m → i < k →
      ¬ 2*n ≡ 3^i+3^j+3^k+3^l+3^m-1 [MOD 2*3^(j+34)]) →
    2 ∈ Nat.digits 3 (4^n)

theorem main : H1 → H2 → H3 → OMA.R_OeisA259667_conjecture_2_R1.H2 := by
  intro hit more rest n size
  by_contra miss
  have no (z : ℕ) (e : 2^(2*n)/3^z%3=2) : False := by
    rw [pow_mul,show 2^2=4 by decide] at e
    have g := Nat.getD_digits (4^n) z (b:=3) (by decide)
    rw [e] at g
    by_cases h : z < (Nat.digits 3 (4^n)).length
    · rw [List.getD_eq_getElem _ _ h] at g
      exact miss (g ▸ List.getElem_mem (l:=Nat.digits 3 (4^n)) h)
    rw [List.getD_eq_default _ _ (by omega)] at g
    omega
  apply miss
  apply rest n size
  · intro i j k u v a b eq
    obtain ⟨z,_,e⟩ := hit i j k u v a b (2*n) eq
    exact no z e
  · intro i j k l m u v a b c eq
    obtain ⟨z,_,e⟩ := more i j k l m u v a b c (2*n) eq
    exact no z e

end OMA.R_OeisA259667_conjecture_2_R1_H2_R3

