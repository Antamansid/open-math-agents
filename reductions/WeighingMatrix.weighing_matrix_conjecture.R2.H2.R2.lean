import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2
import Mathlib

/-! A tournament threshold for conference matrices.
Each transitive four-set contributes four to the ordered count
of two vertices with two distinct common outneighbors. Up to
floor(q/2) extra four-sets above the convexity bound are allowed.
A nonzero codegree deviation in a regular tournament costs more
than 2q in squared error, via commutation with the signed core.
The construction adjoins a border to the signed tournament core. -/
namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R2

open WeighingMatrix

def H1 : Prop :=
  ∀ q : ℕ, 6 ≤ q → ∀ A : Fin (4*q-1) → Fin (4*q-1) → ℤ,
    ((∀ i j, A i j=0 ∨ A i j=1) ∧
    (∀ i j, A i j+A j i=if i=j then 0 else 1) ∧
    let c := fun i j => ∑ k, A i k*A j k
    (∑ i, ∑ j, if i=j then 0 else c i j*(c i j-1)) <
      (4*(q:ℤ)-1)*(4*q-2)*(q-1)*(q-2)+2*(q:ℤ)+1) →
    ∃ W, IsWeighingMatrix (n := 4*q) (4*q-1) W

def H2 : Prop :=
  ∀ q : ℕ, Odd q → 56 < 4*q-1 → ¬ IsPrimePow (4*q-1) →
    ∃ A : Fin (4*q-1) → Fin (4*q-1) → ℤ,
    (∀ i j, A i j=0 ∨ A i j=1) ∧
    (∀ i j, A i j+A j i=if i=j then 0 else 1) ∧
    let c := fun i j => ∑ k, A i k*A j k
    (∑ i, ∑ j, if i=j then 0 else c i j*(c i j-1)) <
      (4*(q:ℤ)-1)*(4*q-2)*(q-1)*(q-2)+2*(q:ℤ)+1

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H2 := by
  intro transfer search q hq big composite
  obtain ⟨A,h⟩ := search q hq big composite
  exact transfer q (by omega) A h

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R2

