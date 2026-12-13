import OMAReductions.R_OeisA76495_conjecture_R2
import Mathlib

/-! Reconstruction after removing the full largest prime power.
The cofactor is m=2^a u^2. The two successive divisions below determine
both the missing prime and its full power. The bound on a depends on u
alone, so the finite computation discards infinite families of inputs. -/
namespace OMA.R_OeisA76495_conjecture_R2_H4_R2
open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    sigma 1 n % n = 5 →
    ∃ a u e : ℕ, 2 ≤ a ∧ 3 ≤ u ∧ Odd u ∧ 2 ≤ e ∧ Even e ∧
      2^a ≤ 16*(sigma 1 (u^2))^2+5 ∧
      let m := 2^a*u^2
      let S := (2*2^a-1)*sigma 1 (u^2)
      let B := m-S%m
      let q := S/B
      let C := S%B
      2 ≤ q ∧ (q+1).Prime ∧ (∀ r ∈ m.primeFactors, r < q+1) ∧
      0 < C ∧ C*(q+1)^e = S+5*q ∧ n=(q+1)^e*m

def H2 : Prop :=
  ∀ u a : ℕ, 3 ≤ u → u < 1024 → Odd u → 2 ≤ a →
    2^a ≤ 16*(sigma 1 (u^2))^2+5 →
    let m := 2^a*u^2
    let S := (2*2^a-1)*sigma 1 (u^2)
    let B := m-S%m
    let q := S/B
    let C := S%B
    2 ≤ q → 0 < C → ¬ C*(q+1)^2 ∣ S+5*q

def H3 : Prop :=
  ∀ u a : ℕ, 1024 ≤ u → Odd u → 2 ≤ a →
    2^a ≤ 16*(sigma 1 (u^2))^2+5 →
    let m := 2^a*u^2
    let S := (2*2^a-1)*sigma 1 (u^2)
    let B := m-S%m
    let q := S/B
    let C := S%B
    2 ≤ q → (q+1).Prime → (∀ r ∈ m.primeFactors, r < q+1) →
    0 < C → ∀ e : ℕ, 2 ≤ e → Even e → C*(q+1)^e ≠ S+5*q

theorem main : H1 → H2 → H3 → OMA.R_OeisA76495_conjecture_R2.H4 := by
  intro recovery small large n ev count odd four eq
  obtain ⟨a,u,e,ha,hu,ou,he,oe,cap,hq,pr,maximal,hc,hit,_⟩ :=
    recovery n ev count odd four eq
  rcases lt_or_ge u 1024 with lo|hi
  · apply small u a hu lo ou ha cap hq hc
    rw [← hit]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ he)
  exact large u a hi ou ha cap hq pr maximal hc e he oe hit

end OMA.R_OeisA76495_conjecture_R2_H4_R2

