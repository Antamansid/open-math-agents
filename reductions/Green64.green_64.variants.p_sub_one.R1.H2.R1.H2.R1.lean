import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H2_R1
import Mathlib

/-! A logarithmic family of one-sided Möbius estimates.
Group p−1 by its maximal square factor d². For d>D the total cost is bounded
by summing M/d² over all integers, independently of any prime distribution.
For d≤D it suffices to control each signed sum on the progression p=1 mod d².
The normalizing count uses all primes 3 mod 4 in the dyadic interval. -/

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.Moebius

/-- Finite transfer with a free cut-off D and normalization B. -/
def H1 : Prop :=
  ∀ (M D B : ℕ) (A : Finset ℕ), 0 < D → A ⊆ Icc 2 M →
    (∀ d ∈ Icc 1 D, (16:ℤ)*d^2*
      (∑ p ∈ A.filter (fun p => d^2 ∣ p-1), μ ((p-1)/d^2)) ≤ B) →
    (D:ℤ)*(8*(∑ p ∈ A, (-1:ℤ)^Ω (p-1)) - B) ≤ 8*(M:ℤ)

/-- A weak lower bound from the prime number theorem modulo four. -/
def H2 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, 16*x ≤ (⌈64*Real.log (2*(x:ℝ))⌉₊+1) *
    ((Ico x (2*x)).filter fun p => p.Prime ∧ p%4 = 3).card

/-- Uniform one-sided Möbius bound for the logarithmic range of square divisors. -/
def H3 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X, ∀ d ∈ Icc 1 (⌈64*Real.log (2*(x:ℝ))⌉₊+1),
    let A := (Ico x (2*x)).filter fun p => p.Prime ∧ p%12 = 7
    (16:ℤ)*d^2*(∑ p ∈ A.filter (fun p => d^2 ∣ p-1), μ ((p-1)/d^2)) ≤
      (((Ico x (2*x)).filter fun p => p.Prime ∧ p%4 = 3).card:ℤ)

theorem main : H1 → H2 → H3 → OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1.H2 := by
  rintro h ⟨X,hX⟩ ⟨Y,hY⟩ hinf N
  obtain ⟨q,⟨hq,hp⟩,hgt⟩ := hinf.exists_gt (max N (max X Y))
  let x := 2*q+1
  let D := ⌈64*Real.log (2*(x:ℝ))⌉₊+1
  let A := (Ico x (2*x)).filter fun p => p.Prime ∧ p%12 = 7
  let B := ((Ico x (2*x)).filter fun p => p.Prime ∧ p%4 = 3).card
  have hx : 2 ≤ x := by unfold x; omega
  have hD : 0 < D := Nat.succ_pos _
  have sub : A ⊆ Icc 2 (2*x) := by
    intro p hp'
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp hp').1
    exact mem_Icc.mpr ⟨hx.trans ha,hb.le⟩
  have hc : 16*x ≤ D*B := hX x (by unfold x; omega)
  have he := h (2*x) D B A hD sub (hY x (by unfold x; omega))
  refine ⟨q,by omega,hq,hp,?_⟩
  change 4*(∑ p ∈ A, (-1:ℤ)^Ω (p-1)) ≤ (B:ℤ)
  have hcz : (16:ℤ)*x ≤ (D:ℤ)*B := by exact_mod_cast hc
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < D by exact_mod_cast hD)
  linarith

end OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1_H2_R1
