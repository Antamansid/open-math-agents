import OMAReductions.R_oeis_a377224_R1

/-! Split off the square factors in the branch of 3-adic valuation one.
The companion proof of H1 uses a quaternion of norm 2p with real part 3
to escape the aligned residue class, for any square divisor p^2 > 1.
For the analytic treatment see S. Wang, arXiv:2611.14161, Section 7.2.
-/

namespace OMA.R_oeis_a377224_R1_H3_R2

def H1 : Prop := ∀ n : ℕ, (n%9=2 ∨ n%9=5) → ¬Squarefree (20*n+2) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

def H2 : Prop := ∀ n : ℕ, (n%9=2 ∨ n%9=5) → Squarefree (20*n+2) →
    ∃ k y z : ℤ, 25*k^2+y^2+z^2=20*(n:ℤ)+2

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1.H3 := by
  intro h₁ h₂ n hn
  by_cases h : Squarefree (20*n+2)
  · exact h₂ n hn h
  · exact h₁ n hn h

end OMA.R_oeis_a377224_R1_H3_R2
