import OMAReductions.R_oeis_a379724_R1
import Mathlib

/-!
Square and twice-square branches for almost perfect numbers.
The Jacobi-symbol obstruction in aiViXra 2610.0070, Lemma 11.18,
applies to arbitrary squares. Applying it to geometric subsums
constrains every divisor of every odd-prime exponent plus one.
In the twice-square branch the full 2-part gives a Mersenne
coprimality test, always excluding the factor 3.
-/
namespace OMA.R_oeis_a379724_R1_H1_R2
open OMA.S_oeis_a379724

def H1 : Prop :=
  ∀ n : ℕ, n ≠ 0 → Odd (sigma n) →
    (∃ x : ℕ, n=x^2) ∨ (∃ x : ℕ, n=2*x^2)

def H2 : Prop :=
  ∀ x : ℕ, x ≠ 0 → sigma (x^2) = 2*x^2-1 →
    ∀ p d : ℕ, p.Prime → Odd p → d ∣ (x^2).factorization p + 1 →
      (p%8=1 → d%8=1 ∨ d%8=7) ∧ (p%8=3 → d%8=1 ∨ d%8=5) ∧
      (p%8=5 → d%8=1 ∨ d%8=3)

def H3 : Prop :=
  ∀ x : ℕ, x ≠ 0 → sigma (2*x^2) = 2*(2*x^2)-1 →
    ¬ 3 ∣ x ∧ ∀ d : ℕ, d ∣ (2*x^2).factorization 2 + 1 →
      Nat.Coprime x (2^d-1)

def H4 : Prop :=
  ∀ c x : ℕ, c ∈ ({1,2} : Finset ℕ) → 2 ≤ c*x^2 →
    sigma (c*x^2) = 2*(c*x^2)-1 →
    (c = 1 → ∀ p d : ℕ, p.Prime → Odd p → d ∣ (x^2).factorization p + 1 →
      (p%8=1 → d%8=1 ∨ d%8=7) ∧ (p%8=3 → d%8=1 ∨ d%8=5) ∧
      (p%8=5 → d%8=1 ∨ d%8=3)) →
    (c = 2 → ¬ 3 ∣ x ∧ ∀ d : ℕ, d ∣ (2*x^2).factorization 2 + 1 →
      Nat.Coprime x (2^d-1)) →
    ∃ q : ℕ, c*x^2 = 2^q

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a379724_R1.H1 := by
  intro shape sq twice residual k hk hs
  have ho : Odd (sigma k) := Nat.odd_iff.mpr (by omega)
  rcases shape k (by omega) ho with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · have hx : x ≠ 0 := by intro h; simp [h] at hk
    simpa only [one_mul] using residual 1 x (by decide)
      (by simpa only [one_mul] using hk) (by simpa only [one_mul] using hs)
      (fun _ => sq x hx hs) (by intro h; contradiction)
  · have hx : x ≠ 0 := by intro h; simp [h] at hk
    exact residual 2 x (by decide) hk hs (by intro h; contradiction) (fun _ => twice x hx hs)

end OMA.R_oeis_a379724_R1_H1_R2
