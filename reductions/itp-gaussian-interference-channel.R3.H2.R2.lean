import OMAReductions.R_itp_gaussian_interference_channel_R3
import Mathlib

/-!
Separate exterior rates by a nonnegative integer functional with two
units of slack. One unit absorbs all message-count rounding losses
once the block length dominates the sum of coefficients. The remaining
converse is a family of grid bounds in integer dimensions.
-/
namespace OMA.R_itp_gaussian_interference_channel_R3_H2_R2
open MeasureTheory OMA.S_itp_gaussian_interference_channel
open scoped ENNReal Classical

def H1 : Prop := ∀ a b P Q : ℝ, 0 < P → 0 < Q →
    let S := {x : ℝ × ℝ | InGaussianHKRegion a b P Q x.1 x.2}
    Convex ℝ S ∧ (0,0) ∈ S ∧
      ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        ∀ y : ℝ × ℝ, 0 ≤ y.1 → 0 ≤ y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ S

def H2 : Prop := ∀ S : Set (ℝ × ℝ), Convex ℝ S → (0,0) ∈ S →
    (∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
      ∀ y : ℝ × ℝ, 0 ≤ y.1 → 0 ≤ y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ S) →
    ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → (r,t) ∉ closure S →
    ∃ A B K : ℕ, (∀ x ∈ S, (A:ℝ)*x.1 + (B:ℝ)*x.2 ≤ K) ∧
      (K:ℝ)+2 ≤ (A:ℝ)*r + (B:ℝ)*t

def H3 : Prop := ∀ (A B K n : ℕ) (r t : ℝ), A+B ≤ n → (K:ℝ)+2 ≤ (A:ℝ)*r + (B:ℝ)*t →
    let M := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
    let N := Nat.max 1 ⌊(2:ℝ) ^ ((n:ℝ)*t)⌋₊
    0 < M ∧ 0 < N ∧ 2^(n*(K+1)) ≤ M^A*N^B

def H4 : Prop := ∀ a b P Q : ℝ, 0 ≤ a → 0 ≤ b → 0 < P → 0 < Q →
    ∀ A B K : ℕ,
    (∀ x : ℝ × ℝ, InGaussianHKRegion a b P Q x.1 x.2 → (A:ℝ)*x.1 + (B:ℝ)*x.2 ≤ K) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∃ n ≥ m, ∀ M N : ℕ,
    0 < M → 0 < N → 2^(n*(K+1)) ≤ M^A*N^B →
    let s := Real.sqrt ((n:ℝ)+1)
    let f := fun z : Fin n → ℝ => ENNReal.ofReal (∏ l, gaussianPdf1D 1 (z l))
    let E := fun (X : Fin M → Fin n → ℝ) (Y : Fin N → Fin n → ℝ) =>
      let A := fun i j l => X i l + a * Y j l
      let B := fun i j l => b * X i l + Y j l
      (1 / ((M*N : ℕ) : ℝ)) * (
        (∫⁻ y, ⨅ k : Fin M, ∑ i, ∑ j, if k ≠ i then f (y - A i j) else 0).toReal +
        (∫⁻ y, ⨅ k : Fin N, ∑ i, ∑ j, if k ≠ j then f (y - B i j) else 0).toReal)
    ∀ (u : Fin M → Fin n → ℤ) (v : Fin N → Fin n → ℤ),
      let X := fun i l => (u i l:ℝ) / s
      let Y := fun j l => (v j l:ℝ) / s
      (∀ i, ∑ l, (X i l)^2 ≤ n * P) → (∀ j, ∑ l, (Y j l)^2 ≤ n * Q) →
      ε < E X Y

theorem main : H1 → H2 → H3 → H4 → OMA.R_itp_gaussian_interference_channel_R3.H2 := by
  intro geo sep grow grid a b P Q ha hb hP hQ r t hr ht outside
  obtain ⟨conv,zero,down⟩ := geo a b P Q hP hQ
  obtain ⟨A,B,K,cap,margin⟩ := sep _ conv zero down r t hr ht outside
  obtain ⟨ε,pos,large⟩ := grid a b P Q ha hb hP hQ A B K cap
  refine ⟨ε,pos,?_⟩
  intro m
  obtain ⟨n,hn,obs⟩ := large (max m (A+B))
  obtain ⟨pm,pn,bound⟩ := grow A B K n r t (le_of_max_le_right hn) margin
  exact ⟨n,le_of_max_le_left hn,obs _ _ pm pn bound⟩

end OMA.R_itp_gaussian_interference_channel_R3_H2_R2
