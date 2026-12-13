import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2
import Mathlib

/-! Lift a possible midpoint collision using shifted sums of rising factorials.
For P(X) = sum_{j<p} (X+1)...(X+j), the value at zero is the left factorial.
At an offending prime the branch above zero must either be constant modulo
p^2 or survive at every higher precision. H3 and H4 exclude these two
distinct phenomena. H1 is a simultaneous checkpoint for both odd classes. -/
namespace OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2
open Kurepa Finset Polynomial
open OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2

private theorem evalBlock (p x : ℕ) :
    (∑ j ∈ range p, ∏ i ∈ range j, (X + C (i+1) : ℕ[X])).eval x =
      ∑ j ∈ range p, (x+1).ascFactorial j := by
  change (evalRingHom x) (∑ j ∈ range p, ∏ i ∈ range j, (X + C (i+1) : ℕ[X])) = _
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  change eval x (∏ i ∈ range j, (X + C (i+1) : ℕ[X])) = _
  rw [eval_prod,Nat.ascFactorial_eq_prod_range]
  apply prod_congr rfl
  intro i hi
  rw [eval_add,eval_X,eval_C]
  omega

private theorem prime_at_checkpoint (N p : ℕ) (h : p ≤ N) (pr : p.Prime)
    (div : p ∣ left_factorial p) : p ∣ (left_factorial N).gcd N.factorial := by
  refine Nat.dvd_gcd ?_ (pr.dvd_factorial.mpr h)
  induction N, h using Nat.le_induction with
  | base => exact div
  | succ k le ih =>
    rw [left_succ]
    exact dvd_add ih (pr.dvd_factorial.mpr le)

def H1 : Prop :=
  (left_factorial (2^20)).gcd ((2^20 : ℕ).factorial) = 2

def H2 : Prop :=
  ∀ (p : ℕ) (P : ℕ[X]), p.Prime → p ∣ P.eval 0 →
    (∀ x : ℕ, p ∣ x → P.eval x ≡ P.eval 0 [MOD p^2]) ∨
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℕ, x < p^k ∧ p ∣ x ∧ p^k ∣ P.eval x)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p%4 = 1 → 2^20 < p → p ∣ left_factorial p →
    ∃ x : ℕ, p ∣ x ∧ ¬ (∑ j ∈ range p, (x+1).ascFactorial j) ≡ left_factorial p [MOD p^2]

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p%4 = 1 → 2^20 < p →
    ∃ k : ℕ, 2 ≤ k ∧ ∀ x : ℕ, x < p^k → p ∣ x →
      ¬p^k ∣ ∑ j ∈ range p, (x+1).ascFactorial j

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1 := by
  intro small lift variation stop r pr collision
  let p := 4*r+1
  let : Fact p.Prime := ⟨pr⟩
  have div := (midpoint_collision_iff p (2*r) (by unfold p; omega)).mp collision
  have cl : p%4=1 := by unfold p; omega
  have big : 2^20 < p := by
    by_contra! h
    have d := prime_at_checkpoint _ p h pr div
    unfold H1 at small
    rw [small] at d
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    have lp : 2 ≤ p := pr.two_le
    omega
  let P : ℕ[X] := ∑ j ∈ range p, ∏ i ∈ range j, (X + C (i+1) : ℕ[X])
  have atZero : P.eval 0 = left_factorial p := by
    unfold P
    rw [evalBlock]
    simp [left_factorial]
  rcases lift p P pr (by rwa [atZero]) with flat|all
  · obtain ⟨x,hx,ne⟩ := variation p pr cl big div
    have h := flat x hx
    rw [atZero] at h
    exact ne ((evalBlock p x) ▸ h)
  obtain ⟨k,hk,no⟩ := stop p pr cl big
  obtain ⟨x,bd,hx,d⟩ := all k (by omega)
  apply no x bd hx
  rwa [← evalBlock]

end OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2

