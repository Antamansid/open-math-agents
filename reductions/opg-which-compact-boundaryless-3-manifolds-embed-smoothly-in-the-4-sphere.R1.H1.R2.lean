import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1
import Mathlib

/-!
The obstruction is an integral lattice calculation on the face identifications.
For a genuine simplicial triangulation without repetitions these are the
top coboundaries. Alexander duality (Hatcher, Algebraic Topology, Cor. 3.45)
would identify the top cohomology with reduced H₀ of the complement.
In particular that group has no element of order two. H1 isolates precisely
the required saturation, including the comparison for codes with repeated
or reordered tetrahedra. No connectedness premise is used.

H2 works for arbitrary lists. Every relation has even coordinate sum, so
the classes of the basis vectors are nonzero. Saturation separates each
such class from its negative, allowing one coherent choice of signs.
-/

namespace OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R2
open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

def H1 : Prop :=
  ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
    let e := fun (i j : Fin code.2.length) => if j = i then (1 : ℤ) else 0
    let z := fun (i : Fin code.2.length) (p : ℕ) => if p % 2 = 1 then -e i else e i
    let R := {r : Fin code.2.length → ℤ |
      ∃ i j : Fin code.2.length,
        let t₁ := code.2.getD i.val []
        let t₂ := code.2.getD j.val []
        (∃ v ∈ t₁, v ∉ t₂) ∧
        ∃ p < 4, ∃ q < 4,
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          f₁.length = 3 ∧
            (((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) ∧
              r = z i p + z j q) ∨
             ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) ∧
              r = z i p - z j q))}
    let B := AddSubgroup.closure R
    ∀ x, x + x ∈ B → x ∈ B

def H2 : Prop :=
  ∀ code : TriangulationCode,
    let e := fun (i j : Fin code.2.length) => if j = i then (1 : ℤ) else 0
    let z := fun (i : Fin code.2.length) (p : ℕ) => if p % 2 = 1 then -e i else e i
    let R := {r : Fin code.2.length → ℤ |
      ∃ i j : Fin code.2.length,
        let t₁ := code.2.getD i.val []
        let t₂ := code.2.getD j.val []
        (∃ v ∈ t₁, v ∉ t₂) ∧
        ∃ p < 4, ∃ q < 4,
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          f₁.length = 3 ∧
            (((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) ∧
              r = z i p + z j q) ∨
             ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) ∧
              r = z i p - z j q))}
    let B := AddSubgroup.closure R
    (∀ x, x + x ∈ B → x ∈ B) →
    ∃ mask < 2 ^ code.2.length,
      ∀ i < code.2.length, ∀ j < code.2.length,
        let t₁ := code.2.getD i []
        let t₂ := code.2.getD j []
        (∃ v ∈ t₁, v ∉ t₂) →
        ∀ p < 4, ∀ q < 4,
          let f₁ := t₁.take p ++ t₁.drop (p + 1)
          let f₂ := t₂.take q ++ t₂.drop (q + 1)
          let x₀ := f₁.getD 0 0
          let x₁ := f₁.getD 1 0
          let x₂ := f₁.getD 2 0
          let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
          let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
          f₁.length = 3 →
            ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
            ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)

theorem main : H1 → H2 → OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1.H1 := by
  intro sat build code hc he
  exact build code (sat code hc he)

end OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R2
