import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1
import Mathlib

/-! Compare a fixed colour shift for five-cycles with the gain from a pentagon colouring.
The shift condition is sufficient only. It is not asserted to follow from the limit. -/

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1

open SimpleGraph Erdos183

/-- Iterate the two-colour pentagon template on triangle-free colourings. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ t : ℕ,
    5^t * (multicolourTriangleRamsey k - 1) < multicolourTriangleRamsey (k+2*t)

/-- An eventual fixed-factor comparison along arbitrarily large fixed even shifts.
The threshold can depend on the shift. -/
def H2 : Prop :=
  ∀ T : ℕ, ∃ t ≥ T, ∃ K : ℕ, ∀ k ≥ K,
    multicolourGraphRamsey (k+2*t) (cycleGraph 5) ≤
      4^t * (multicolourTriangleRamsey k - 1)

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1.H2 := by
  intro h₁ h₂ M
  obtain ⟨t,ht,K,hK⟩ := h₂ (4*M)
  have hg (j : ℕ) : (j+4)*4^j ≤ 4*5^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.zero_le (j*4^j)]
  have hs : M*4^t ≤ 5^t := by
    have := (Nat.mul_le_mul_right (4^t) (show 4*M ≤ t+4 by omega)).trans (hg t)
    rw [mul_assoc] at this
    omega
  refine ⟨K+1+2*t,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2*t := ⟨n-2*t,by omega⟩
  rw [Erdos554.multicolourGraphRamsey_completeGraph_three]
  have h := h₁ k (by omega) t
  refine ⟨Nat.zero_lt_of_lt h,?_⟩
  calc
    _ ≤ M*(4^t*(multicolourTriangleRamsey k-1)) := Nat.mul_le_mul_left _ (hK k (by omega))
    _ = M*4^t*(multicolourTriangleRamsey k-1) := (mul_assoc ..).symm
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans h.le

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1
