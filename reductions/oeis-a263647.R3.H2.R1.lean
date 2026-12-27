import OMAReductions.R_oeis_a263647_R3
import Mathlib

/-! A denser count for the upper endpoint of the A263647 common-prime window.
Use three disjoint images of the 19m by 12m rectangle.
The resulting
exponent is at most 24 sqrt(p/684) + 24 instead of sqrt(p) asymptotically.
The polynomial lower cutoff is unchanged. -/

namespace OMA.R_oeis_a263647_R3_H2_R1

/-- A finite cardinality bound, also for composite positive exponents. -/
def H1 : Prop :=
  ∀ p q m : ℕ, 0 < p → q.Prime → q ∣ 2^p - 1 → q ∣ 3^p - 1 →
    3^(24*m) ≤ q → 684 * m^2 ≤ p

/-- The outstanding interval has a smaller upper exponential rate. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ q : ℕ, q.Prime → p^2 < q →
    q < 3^(24 * (p/684).sqrt + 24) →
    ¬ (q ∣ 2^p - 1 ∧ q ∣ 3^p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a263647_R3.H2 := by
  rintro count ⟨N,rest⟩
  refine ⟨N, ?_⟩
  rintro p hp big q hq lo _ ⟨h2,h3⟩
  apply rest p hp big q hq lo _ ⟨h2,h3⟩
  by_contra! h
  let m := (p/684).sqrt + 1
  have he : 24*m = 24 * (p/684).sqrt + 24 := by unfold m; omega
  have le := count p q m hp.pos hq h2 h3 (by rwa [he])
  have lt : p / 684 < m^2 := by simpa [m, pow_two] using Nat.lt_succ_sqrt (p/684)
  omega

end OMA.R_oeis_a263647_R3_H2_R1
