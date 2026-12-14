import OMAReductions.R_oeis_a068890_R1_H1_R1
import Mathlib

/-!
Sharp local obstruction for even bases and odd exponents.
Four places already eliminate all multiples of 25. For the other odd
exponents arbitrary prescribed lengths can pass the parity test, so
the remaining problem involves the full decimal expansion.
-/

namespace OMA.R_oeis_a068890_R1_H1_R1_H2_R1

open OMA.S_oeis_a068890

def H1 : Prop :=
  Set.Finite {n : ℕ | 10 ≤ n ∧ Odd n ∧ ¬ 25 ∣ n ∧ ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
    (m ^ n % 200 = 16 ∨ m ^ n % 200 = 32 ∨ m ^ n % 200 = 56 ∨ m ^ n % 200 = 72 ∨ m ^ n % 200 = 96) ∧
    (5 ∣ n → m ^ n % 200 = 32) ∧ DigitsAlternateParity (m ^ n)}

def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    ((∃ m : ℕ, Even m ∧ ∀ j < 4, m ^ n / 10 ^ j % 2 = j % 2) ↔ ¬ 25 ∣ n)

theorem main : H1 → H2 → OMA.R_oeis_a068890_R1_H1_R1.H2 := by
  intro small sharp
  apply ((Set.finite_Iio 10).union small).subset
  rintro n ⟨_,ho,m,hm,he,ht,hu,ha⟩
  by_cases hn : n < 10
  · exact Or.inl hn
  have hx : 1000 ≤ m ^ n :=
    le_trans (by decide : 1000 ≤ (2:ℕ)^10)
      ((Nat.pow_le_pow_left hm 10).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hd : Nat.digits 10 (m ^ n) = [m ^ n % 10, m ^ n / 10 % 10] ++
      [m ^ n / 100 % 10, m ^ n / 1000 % 10] ++ Nat.digits 10 (m ^ n / 10000) := by
    rw [Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_def' (by norm_num) (by omega)]
    simp only [Nat.div_div_eq_div_mul]
    rfl
  have hh := ha _ _ _ _ hd
  have h25 : ¬ 25 ∣ n := by
    apply (sharp n ho).mp
    refine ⟨m,he,?_⟩
    intro j hj
    interval_cases j <;> norm_num <;> omega
  refine Or.inr ⟨by omega, ho, h25, m, hm, he, ht, hu, ?_, ha⟩
  rintro ⟨d,rfl⟩
  have hres : ∀ i : Fin 25, i.val ^ 5 % 25 = 0 ∨ i.val ^ 5 % 25 = 1 ∨
      i.val ^ 5 % 25 = 7 ∨ i.val ^ 5 % 25 = 18 ∨ i.val ^ 5 % 25 = 24 := by decide
  have hy := hres ⟨m ^ d % 25, Nat.mod_lt _ (by decide)⟩
  dsimp only at hy
  rw [← Nat.pow_mod, ← pow_mul, mul_comm d 5] at hy
  omega

end OMA.R_oeis_a068890_R1_H1_R1_H2_R1
