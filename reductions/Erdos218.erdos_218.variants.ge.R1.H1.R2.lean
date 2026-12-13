import OMAReductions.R_Erdos218_erdos_218_variants_ge_R1
import Mathlib

/-! Dyadic triple parity for Erdős 218.
Break ties by position. The product of three pairwise signs is
the parity sign of the permutation sorting the triple. Its sum
is twice the bias at spacing h minus that at spacing 2h, up to
a boundary term of absolute value at most 2h. Iterating only
requires a limit at each fixed spacing, with no uniform rate. -/
namespace OMA.R_Erdos218_erdos_218_variants_ge_R1_H1_R2
open Filter Finset

def H1 : Prop :=
  ∀ g : ℕ → ℕ, (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let h := 2^j
      let s := fun x y : ℕ => if x ≤ y then (1:ℝ) else -1
      |∑ i ∈ range N, s (g i) (g (i+h)) * s (g (i+h)) (g (i+2*h)) *
        s (g i) (g (i+2*h))| < ε * N) →
    {n | g n ≤ g (n+1)}.HasDensity (1/2)

def H2 : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let h := 2^j
      let s := fun x y : ℕ => if x ≤ y then (1:ℝ) else -1
      |∑ i ∈ range N, s (primeGap i) (primeGap (i+h)) * s (primeGap (i+h)) (primeGap (i+2*h)) *
        s (primeGap i) (primeGap (i+2*h))| < ε * N

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_ge_R1.H1 := by
  intro transfer parity
  exact transfer primeGap parity

end OMA.R_Erdos218_erdos_218_variants_ge_R1_H1_R2

