import FormalConjectures.OEIS.«262446»
import Mathlib

/-!
The finite certificate supplies two distinct pairs outside the seven singleton indices.
For the remaining range, one squaring per block gives all ordered pair counts in
base (N+1)^2. Remove the diagonal when testing for an unordered singleton.
-/
namespace OMA.R_OeisA262446_conjecture_2_R2

open Finset OeisA262446

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 3000 → (a n = 1 ↔ n ∈ singletons)

def H2 : Prop :=
  ∀ n N : ℕ, 3 < n → n ≤ N →
    let B := (N+1)^2
    let X := ∑ i ∈ Icc 1 N, B^(b i)
    X^2 / B^(b n) % B = 2 * a n + ((Icc 1 N).filter (fun i => 2 * b i = b n)).card

def H3 : Prop :=
  ∀ M : ℕ, 3000 ≤ M →
    let N := 2*M
    let B := (N+1)^2
    let X := ∑ i ∈ Icc 1 N, B^(b i)
    ∀ n : ℕ, M < n → n ≤ N →
      X^2 / B^(b n) % B ≠ 2 + ((Icc 1 N).filter (fun i => 2 * b i = b n)).card

theorem main : H1 → H2 → H3 → type_of% @OeisA262446.conjecture_2 := by
  intro small digits large n hn
  by_cases hu : n ≤ 3000
  · exact small n hn hu
  have hns : n ∉ singletons := by simp [singletons]; omega
  refine ⟨fun h => ?_, fun h => (hns h).elim⟩
  apply False.elim
  apply large (n-1) (by omega) n (by omega) (by omega)
  simpa only [h, mul_one] using digits n (2*(n-1)) hn (by omega)

end OMA.R_OeisA262446_conjecture_2_R2
