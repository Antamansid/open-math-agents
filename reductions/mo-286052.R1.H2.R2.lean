import OMAReductions.R_mo_286052_R1
import Mathlib

/-!
Remove the whole initial interval of certified sums before measuring
the remaining deficit. Its endpoint has full logarithmic exponent.
The second hypothesis counts only values above this endpoint and uses
the known length of the interval. The high tail remains open.
-/
namespace OMA.R_mo_286052_R1_H2_R2
open OMA.S_mo_286052 Finset
open scoped Classical

private theorem pieces (S : Finset ℕ) (F : ℕ → Prop) [DecidablePred F] (b : ℕ)
    (h : range (b+1) ⊆ S.filter F) :
    let V := S.filter fun t => b < t
    let A := V.filter F
    (S.filter F).card = b+1+A.card ∧ S \ S.filter F = V \ A := by
  intro V A
  have he : S.filter F = range (b+1) ∪ A := by
    ext x
    by_cases hx : x < b+1
    · exact iff_of_true (h (mem_range.mpr hx)) (mem_union_left _ (mem_range.mpr hx))
    · simp [A,V,hx,show b < x by omega]
  have hd : Disjoint (range (b+1)) A := by
    rw [disjoint_left]
    intro x hx ha
    have := (mem_filter.mp (mem_filter.mp ha).1).2
    have := mem_range.mp hx
    omega
  constructor
  · rw [he,card_union_of_disjoint hd,card_range]
  · ext x
    by_cases hx : x < b+1
    · have h1 := h (mem_range.mpr hx)
      have h2 : x ∉ V := fun hv => (show ¬b < x by omega) (mem_filter.mp hv).2
      simp only [mem_sdiff,h1,h2,not_true_eq_false,and_false,false_and]
    · simp [A,V,show b < x by omega]

/-- Every value in this initial interval even admits the shared-column certificate. -/
def H1 : Prop :=
  ∀ h n : ℕ, 1 ≤ h → (2^(6*h+3) + 4*(6*h+1)^2)^(6*h+3) ≤ n+1 →
    ∀ z : ℕ, z^h ≤ (n+1)^((h-1)*(n+1)) →
    z ∈ (R2 (n+1)).filter fun (t : ℕ) => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))

/-- Compare the upper-tail deficit with the exact credit from the low interval.
The parameter h can grow with n. No low-value membership tests occur here. -/
def H2 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
    ∃ h b : ℕ, 2 ≤ h ∧ (2^(6*h+3) + 4*(6*h+1)^2)^(6*h+3) ≤ n+1 ∧
      b^h ≤ (n+1)^((h-1)*(n+1)) ∧ (n+1)^((h-1)*(n+1)) < (b+1)^h ∧
      let V := (R2 (n+1)).filter fun t => b < t
      let A := V.filter fun (t : ℕ) => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
      let c : ℝ := (↑(b+1+A.card : ℕ) : ℝ)
      let u : ℝ := (V \ A).card
      let j : ℝ := ((V \ A) ∩ R (n+2)).card
      c < u → (u-c)+η*c < (2-η)*j

theorem main : H1 → H2 → OMA.R_mo_286052_R1.H2 := by
  rintro hlow ⟨η,hη,N,ht⟩
  refine ⟨η,hη,N,?_⟩
  intro n hn
  obtain ⟨h,b,hh,hsize,hb,_,hhi⟩ := ht n hn
  let S := R2 (n+1)
  let F := fun (t : ℕ) => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
  have hc : range (b+1) ⊆ S.filter F := by
    intro z hz
    have := mem_range.mp hz
    exact hlow h n (by omega) hsize z ((Nat.pow_le_pow_left (by omega : z ≤ b) h).trans hb)
  obtain ⟨he,hd⟩ := pieces S F b hc
  change ((S.filter F).card : ℝ) < ((S \ S.filter F).card : ℝ) →
    (((S \ S.filter F).card : ℝ)-(S.filter F).card)+η*(S.filter F).card <
      (2-η)*((S \ S.filter F) ∩ R (n+2)).card
  rw [he,hd]
  exact hhi

end OMA.R_mo_286052_R1_H2_R2
