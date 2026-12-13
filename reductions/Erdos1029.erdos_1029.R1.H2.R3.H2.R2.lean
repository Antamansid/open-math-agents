import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3
import Mathlib

/-!
Switch the colors of all edges crossing a cut, then delete a hitting set.
The xor around each triangle is invariant. Thus a k-set can become
monochromatic only when every triangle on it has the same parity.
For k ≥ 3 there are just two choices of vertex signs on such a set that
can work. This gives a sufficient criterion with an arbitrary deletion
budget m-n. The unresolved hypothesis H1 concerns the template alone.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2
open Filter Finset
open scoped Classical

def H1 : Prop :=
  ∀ a : ℕ, ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ m : ℕ, n ≤ m ∧ ∃ C : Fin m → Fin m → Bool, (∀ x y, C x y = C y x) ∧
      2 * (((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
        ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
          ((C x y != C y z) != C x z) = c)).card < 2 ^ k * (m-n+1)

def H2 : Prop :=
  ∀ m n k : ℕ, n ≤ m → 3 ≤ k →
    ∀ C : Fin m → Fin m → Bool, (∀ x y, C x y = C y x) →
      2 * (((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
        ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
          ((C x y != C y z) != C x z) = c)).card < 2 ^ k * (m-n+1) →
    ∃ D : Fin m → Fin m → Bool, (∀ x y, D x y = D y x) ∧
      (((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
        ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = c)).card ≤ m-n

def H3 : Prop :=
  ∀ m n k : ℕ, n ≤ m → 3 ≤ k →
    ∀ D : Fin m → Fin m → Bool, (∀ x y, D x y = D y x) →
      (((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
        ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = c)).card ≤ m-n →
    let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
    ∃ Φ : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ,
      Φ ∅ ∅ < 1 ∧
      (∀ R B : Finset (Fin n × Fin n), R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
        ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) ∧
      (∀ R : Finset (Fin n × Fin n), R ⊆ E →
        ∀ S : Finset (Fin n), S.card = k →
          ((∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ R) ∨
           (∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ E \ R)) →
          1 ≤ Φ R (E \ R))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1029_erdos_1029_R1_H2_R3.H2 := by
  intro h hs hd a
  obtain ⟨M, hM⟩ := h a
  refine ⟨M+1, ?_⟩
  intro s h0 k n
  have hk : 3 ≤ k := by unfold k; omega
  obtain ⟨m,hm,C,hC,hb⟩ := hM s (by omega)
  obtain ⟨D,hD,hh⟩ := hs m n k hm hk C hC hb
  exact hd m n k hm hk D hD hh

end OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2
