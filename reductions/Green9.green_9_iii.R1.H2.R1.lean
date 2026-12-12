import OMAReductions.R_Green9_green_9_iii_R1

/-!
Translate a four-letter alphabet into the five-element field using the powers
of 2. A simultaneous cyclic shift on any nonempty subset of coordinates
gives a four-term progression after reordering the shifts as 0,1,3,2.
Averaging all translates preserves density exactly in expectation.
The required estimate on the four-letter cube is a sufficient condition.
-/

namespace OMA.R_Green9_green_9_iii_R1_H2_R1

open Finset

/-- Density transfer to the cube with binary directions only. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset (𝔽₅ n)), (A : Set (𝔽₅ n)).IsAPOfLengthFree 4 →
    ∃ B : Finset (Fin n → ZMod 4), A.card * 4^n ≤ B.card * 5^n ∧
      (∀ x w : Fin n → ZMod 4, (∀ i, w i = 0 ∨ w i = 1) →
        (∀ t : ZMod 4, x + t • w ∈ B) → w = 0)

/-- Exponential saving for the four cyclic shifts on a common coordinate mask. -/
def H2 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ ∀ n : ℕ, N₀ ≤ n →
    ∀ B : Finset (Fin n → ZMod 4),
      (∀ x w : Fin n → ZMod 4, (∀ i, w i = 0 ∨ w i = 1) →
        (∀ t : ZMod 4, x + t • w ∈ B) → w = 0) →
      B.card ^ k * 5 ^ n ≤ C ^ k * (4 ^ n) ^ k

theorem main : H1 → H2 → OMA.R_Green9_green_9_iii_R1.H2 := by
  rintro h ⟨k,C,N,hk,e⟩
  refine ⟨k,C,N,hk,?_⟩
  intro n hn
  classical
  let R := (univ : Finset (𝔽₅ n)).maxAPFreeCard 4
  by_cases z : R = 0
  · change R^k * 5^n ≤ _
    rw [z,zero_pow hk.ne',zero_mul]
    exact Nat.zero_le _
  obtain ⟨A,hA,hR⟩ : ∃ A : Finset (𝔽₅ n), (A : Set (𝔽₅ n)).IsAPOfLengthFree 4 ∧
      R = A.card := by
    let T := (univ : Finset (𝔽₅ n)).powerset.filter
      (fun S : Finset (𝔽₅ n) => (S : Set (𝔽₅ n)).IsAPOfLengthFree ((4 : ℕ) : ℕ∞))
    have hr : R = T.sup (fun A => A.card) := rfl
    have ne : T.Nonempty := by
      by_contra ht
      rw [not_nonempty_iff_eq_empty.mp ht] at hr
      exact z (by simpa using hr)
    obtain ⟨A,ha,eq⟩ := T.exists_mem_eq_sup ne (fun A => A.card)
    exact ⟨A,(mem_filter.mp ha).2,hr.trans eq⟩
  obtain ⟨B,hsize,hfree⟩ := h n A hA
  have hb := e n hn B hfree
  change R^k * 5^n ≤ _
  rw [hR]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4^n)^k by positivity)
  calc
    _ = (A.card * 4^n)^k * 5^n := by ring
    _ ≤ (B.card * 5^n)^k * 5^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize k)
    _ = B.card^k * 5^n * (5^n)^k := by ring
    _ ≤ C^k * (4^n)^k * (5^n)^k := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

end OMA.R_Green9_green_9_iii_R1_H2_R1

