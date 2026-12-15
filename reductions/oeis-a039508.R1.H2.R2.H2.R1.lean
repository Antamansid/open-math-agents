import OMAReductions.R_oeis_a039508_R1_H2_R2
import Mathlib
/-!
These sixteen residual classes form block 2 of @josephabickel's reduction.
Use the accelerated step, following an odd step by its compulsory halving.
If the trajectory has not descended, the square of the assigned weight divided
by one million majorizes the growth factor. This suffices above 4000.
The cofinal question is whether a prefix with low weight always occurs.
-/
namespace OMA.R_oeis_a039508_R1_H2_R2_H2_R1
open OMA.S_oeis_a039508 Finset Function

def H1 : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ 4194304 → x % 1024 ∈ ({235,251,259,263,267,283,299,315,323,347,355,379,387,391,427,443} : Finset ℕ) →
    ∃ i ≤ 352, T^[i] x < x ∨ T^[i] x ∈ ({1,5,19,23,187,347} : Finset ℕ)

def H2 : Prop :=
  ∀ x k : ℕ, 4000 ≤ x →
    (let S : ℕ → ℕ := fun y => if y%2=0 then y/2 else (3*y+5)/2
    ∏ j ∈ range k, if (S^[j] x)%2=0 then (708:ℕ) else 1225) < 1000^k →
    ∃ i ≤ 2*k, T^[i] x < x

def H3 : Prop :=
  ∀ x : ℕ, 4194304 < x → x % 1024 ∈ ({235,251,259,263,267,283,299,315,323,347,355,379,387,391,427,443} : Finset ℕ) →
    ∃ k : ℕ, (let S : ℕ → ℕ := fun y => if y%2=0 then y/2 else (3*y+5)/2
    ∏ j ∈ range k, if (S^[j] x)%2=0 then (708:ℕ) else 1225) < 1000^k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a039508_R1_H2_R2.H2 := by
  intro small drift tail x hx hr
  by_cases hu : x ≤ 4194304
  · obtain ⟨i,_,h⟩ := small x hx hu hr
    exact ⟨i,h⟩
  obtain ⟨k,hk⟩ := tail x (by omega) hr
  obtain ⟨i,_,h⟩ := drift x k (by omega) hk
  exact ⟨i,Or.inl h⟩
end OMA.R_oeis_a039508_R1_H2_R2_H2_R1
