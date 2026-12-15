import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2
import Mathlib

/-!
For k distinct slopes, each pair of atoms with different differences can coincide
in at most one projection. Apply the log tangent bound to the relative fiber masses.
With s distinct differences this gives a loss of at most log(1+(s-1)/k).
Only distributions exceeding the resulting error budget remain in H3.
-/
namespace OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture
open Finset

def H1 : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ (r : Fin k → ℚ), Function.Injective r →
    ∀ (w x y : Fin n → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    let P := fun i j => x j + (r i : ℝ) * y j
    let d := fun j => x j - y j
    (∀ a : Fin n,
      (∑ i : Fin k, ∑ b : Fin n, if P i b = P i a then w b else 0) ≤
      1 + ((k:ℝ)-1) * ∑ b : Fin n, if d b = d a then w b else 0)

def H2 : Prop :=
  ∀ (n k : ℕ), 0 < k → ∀ (w d : Fin n → ℝ) (P : Fin k → Fin n → ℝ),
    (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    (∀ a : Fin n,
      (∑ i : Fin k, ∑ b : Fin n, if P i b = P i a then w b else 0) ≤
      1 + ((k:ℝ)-1) * ∑ b : Fin n, if d b = d a then w b else 0) →
    ∃ i : Fin k, entropy w d -
      Real.log (((k:ℝ)-1 + (univ.image d).card)/k) ≤ entropy w (P i)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (r : Fin k → ℚ), 0 < k ∧ 2 ≤ ε * ((k:ℝ)-1) ∧
      Function.Injective r ∧ (∀ i, r i ≠ -1) ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
        (∀ T : ℝ →ₗ[ℚ] ℝ,
          (ε * ((k : ℝ) - 1) - 1) * entropy w (fun j => x j - y j) <
          (1 + ε) * ((k : ℝ) - 1) * entropy w (fun j => y j - T (x j - y j))) →
        ε * entropy w (fun j => x j - y j) <
          (1+ε) * Real.log (((k:ℝ)-1 + (univ.image (fun j => x j-y j)).card)/k) →
        ∃ i : Fin k, entropy w (fun j => x j - y j) ≤
          (1+ε) * entropy w (fun j => x j + (r i : ℝ)*y j)

theorem main : H1 → H2 → H3 → OMA.R_aist_arithmetic_kakeya_conjecture_R2.H2 := by
  intro pairs bound tail ε hε
  obtain ⟨k,r,hk,ht,hr,hs,hard⟩ := tail ε hε
  refine ⟨k,r,hk,ht,hr,hs,?_⟩
  intro n w x y hw hm hres
  let d := fun j => x j-y j
  let P := fun (i : Fin k) j => x j + (r i : ℝ)*y j
  by_cases h : ε * entropy w d <
      (1+ε) * Real.log (((k:ℝ)-1 + (univ.image d).card)/k)
  · exact hard n w x y hw hm hres h
  obtain ⟨i,hi⟩ := bound n k hk w d P hw hm (pairs n k hk r hr w x y hw hm)
  refine ⟨i,?_⟩
  change entropy w d ≤ (1+ε) * entropy w (P i)
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+ε by linarith)]

end OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2
