import OMAReductions.R_OpenQuantumProblem35_ame_8_10_open_R2
import Mathlib

/-! A stopping rule for the nonlinear packing search.

Every packing with deficit at most three has a unique completion.
For four positions there are at most three unused tuples. One of
their symbols singles out one missing tuple, and consistency of
projections pins its extension on all eight positions. A conflicting
four-set would then require at least four different missing tuples.
No group structure or symmetry of the code is assumed. -/

namespace OMA.R_OpenQuantumProblem35_ame_8_10_open_R2_H1_R1
open OpenQuantumProblem35 Finset

def H1 : Prop :=
  ∀ C : Finset (Config 8 10), 9997 ≤ C.card → C.card ≤ 10000 →
    (∀ S : Finset (Fin 8), S.card = 4 → ∀ x ∈ C, ∀ y ∈ C,
      (∀ i ∈ S, x i = y i) → x = y) →
    ∃! D : Finset (Config 8 10), C ⊆ D ∧ D.card = 10000 ∧
      ∀ S : Finset (Fin 8), S.card = 4 → ∀ x ∈ D, ∀ y ∈ D,
        (∀ i ∈ S, x i = y i) → x = y

def H2 : Prop :=
  ∃ C : Finset (Config 8 10), C.card = 9997 ∧
    ∀ S : Finset (Fin 8), S.card = 4 → ∀ x ∈ C, ∀ y ∈ C,
      (∀ i ∈ S, x i = y i) → x = y

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_8_10_open_R2.H1 := by
  rintro h1 ⟨C,hc,hg⟩
  obtain ⟨D,⟨_,hd,h⟩,_⟩ := h1 C hc.ge (by omega) hg
  refine ⟨D,hd,?_⟩
  intro x hx y hy hne
  by_contra! hlt
  have ht := card_filter_add_card_filter_not (s:= (univ : Finset (Fin 8)))
    (fun i => x i ≠ y i)
  simp only [not_not,card_univ,Fintype.card_fin] at ht
  obtain ⟨S,_,hS,h4⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
    (show 4 ≤ (univ.filter (fun i => x i = y i)).card by omega)
  exact hne (h S h4 x hx y hy (fun i hi => (mem_filter.mp (hS hi)).2))

end OMA.R_OpenQuantumProblem35_ame_8_10_open_R2_H1_R1
