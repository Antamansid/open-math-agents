import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2
import Mathlib

/-!
H1 sharpens the packing observation in desk notes 1799335-1799348. A single
distinguished vertex is hit by every tight packing. H2 greedily follows
the largest available rank in a punctured ball, preferring a return to
the root. Thus in either orientation, each punctured radius-k ball must
contain a directed cycle if there is no short cycle. At a distinguished
root even radius k-1 suffices. H3 is the remaining doubly local case.
-/
namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1
open Matrix Finset

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (k : ℕ) (M : Matrix I I ℝ),
    4 ≤ k → (∀ i, M i i = 0) →
    (∀ i j, i ≠ j → M i j = -1 ∨ M i j = (k:ℝ)-1) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
    ∃ x, (∀ i, ∃ v, 0 < M i v) ∧ ∀ s : Finset I,
    (∀ i ∈ s, ∀ j ∈ s, ∀ v, 0 < M i v → 0 < M j v → i = j) →
    s.card ≤ k ∧ (s.card = k → ∃ i ∈ s, 0 < M i x)

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (k : ℕ) (M : Matrix I I ℝ),
    (∀ i, M i i = 0) → ∀ z : I, ((∀ i, ∃ v, 0 < M i v) ∧ ∀ s : Finset I,
    (∀ i ∈ s, ∀ j ∈ s, ∀ v, 0 < M i v → 0 < M j v → i = j) →
    s.card ≤ k ∧ (s.card = k → ∃ i ∈ s, 0 < M i z)) →
    ¬ (∃ t, t ≤ k ∧ 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
    ∀ i, 0 < M (c i) (c (finRotate t i))) →
    ∀ (x : I) (d : ℕ), d = k ∨ (d+1 = k ∧ x = z) →
      ∃ t, 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
        ∀ i, (c i ≠ x ∧ ∃ j, j ≤ d ∧ ∃ p : ℕ → I, p 0 = x ∧ p j = c i ∧
          ∀ l < j, 0 < M (p l) (p (l+1))) ∧ 0 < M (c i) (c (finRotate t i))

def H3 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (k : ℕ) (M : Matrix I I ℝ),
    4 ≤ k → (∀ i, M i i = 0) →
    (∀ i j, i ≠ j → M i j = -1 ∨ M i j = (k:ℝ)-1) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
    (∀ A : Matrix I I ℝ, A = M ∨ A = Mᵀ →
      ∃ z : I, ∀ (x : I) (d : ℕ), d = k ∨ (d+1 = k ∧ x = z) →
      ∃ t, 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
        ∀ i, (c i ≠ x ∧ ∃ j, j ≤ d ∧ ∃ p : ℕ → I, p 0 = x ∧ p j = c i ∧
          ∀ l < j, 0 < A (p l) (p (l+1))) ∧ 0 < A (c i) (c (finRotate t i))) →
    ∃ t, t ≤ k ∧ 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
    ∀ i, 0 < M (c i) (c (finRotate t i))

theorem main : H1 → H2 → H3 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2.H2 := by
  intro weight greedy residual I _ _ _ k M hk hd ho hor hu hn
  by_contra h
  apply h
  apply residual I k M hk hd ho hor hu hn
  intro A hA
  rcases hA with rfl|rfl
  · obtain ⟨z,hz⟩ := weight I k A hk hd ho hu hn
    exact ⟨z,greedy I k A hd z hz h⟩
  · have hd' : ∀ i, Mᵀ i i = 0 := hd
    have ho' : ∀ i j, i ≠ j → Mᵀ i j = -1 ∨ Mᵀ i j = (k:ℝ)-1 :=
      fun i j he => ho j i he.symm
    have hn' : ∀ i j, 0 ≤ (Mᵀ)⁻¹ i j := by
      rw [← Matrix.transpose_nonsing_inv]
      exact fun i j => hn j i
    obtain ⟨z,hz⟩ := weight I k Mᵀ hk hd' ho' ((Matrix.isUnit_transpose M).mpr hu) hn'
    refine ⟨z,greedy I k Mᵀ hd' z hz ?_⟩
    rintro ⟨t,ht,ht',c,hc,he⟩
    have : NeZero t := ⟨by omega⟩
    apply h
    refine ⟨t,ht,ht',fun i => c (-i),fun i j he => neg_injective (hc he),?_⟩
    intro i
    specialize he (-(finRotate t i))
    rw [Matrix.transpose_apply,finRotate_apply,finRotate_apply] at he
    rw [show -(i+1)+1 = -i by abel] at he
    simpa only [finRotate_apply] using he

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1
