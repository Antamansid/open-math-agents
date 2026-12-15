import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1
import Mathlib

/-!
One prime translate per admissible pattern suffices. Extend the pattern
to make each omitted site composite and larger than any prescribed bound.
This forces unboundedly many starts even with the exact primorial step.
-/
namespace OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1
open Finset

def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
    let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
    1 < d ∧ ∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ (range k).image (fun i => i*d), a%p ≠ r

def H2 : Prop := ∀ (A E : Finset ℕ) (B : ℕ), 0 ∈ A → Disjoint A E →
    (∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ A, a%p ≠ r) →
    ∃ C : Finset ℕ, A ⊆ C ∧ (∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ C, a%p ≠ r) ∧
      ∀ x : ℕ, (∀ a ∈ C, (x+a).Prime) → ∀ e ∈ E, B < x+e ∧ ¬ (x+e).Prime

/-- The one-translate version of the prime tuples conjecture. -/
def H3 : Prop := ∀ A : Finset ℕ, 0 ∈ A →
    (∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ A, a%p ≠ r) →
    ∃ x : ℕ, ∀ a ∈ A, (x+a).Prime

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1.H2 := by
  intro base fill tuples k hk N
  let d := ∏ q ∈ (Icc 1 k).filter Nat.Prime, q
  let A := (range k).image (fun i => i*d)
  let E := Icc 1 (k*d) \ A
  obtain ⟨hd,ad⟩ := base k hk
  change 1 < d at hd
  have zero : 0 ∈ A := mem_image.mpr ⟨0,mem_range.mpr (by omega),zero_mul _⟩
  have gap (i t : ℕ) (u : i < k) (lo : i*d < t) (hi : t < (i+1)*d) : t ∈ E := by
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hi.le.trans (Nat.mul_le_mul_right d u)⟩,?_⟩
    intro mem
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    have := Nat.lt_of_mul_lt_mul_right lo
    have := Nat.lt_of_mul_lt_mul_right hi
    omega
  have one : 1 ∈ E := gap 0 1 (by omega) (by simp) (by simpa using hd)
  have dis : Disjoint A E := disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 h
  obtain ⟨C,sub,good,all⟩ := fill A E (N+k+1) zero dis ad
  obtain ⟨p,hp⟩ := tuples C (sub zero) good
  have large := (all p hp 1 one).1
  refine ⟨p,1,by omega,by omega,by decide,?_,?_⟩
  · intro i hi
    rw [one_mul]
    exact hp _ (sub (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  intro i hi r lo top
  rw [one_mul] at lo top
  change p+i*d < r at lo
  change r < p+(i+1)*d at top
  have hm := gap i (r-p) (by omega) (by omega) (by omega)
  have no := (all p hp (r-p) hm).2
  rwa [Nat.add_sub_of_le (by omega : p ≤ r)] at no

end OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1
