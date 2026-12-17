import OMAReductions.R_opg_domination_in_plane_triangulations_R1

/-!
Select a vertex v and dominate outside its closed neighbourhood at cost
at most two sevenths of the residual order. The exact rounded threshold
is 2*n ≤ 2*degree(v)+1+7*floor(n/4).
H1 is a finite double count, valid without planarity.
H2 isolates the geometric input when common neighbourhoods have size at most two:
the remaining vertices form a connected internally triangulated graph
and the codegree bound forbids every wheel on five vertices. This is
the unpenalized case of Christiansen, Rotenberg and Rutschmann,
Triangulations Admit Dominating Sets of Size 2n/7, Theorem 1.
H3 keeps the remaining triangulations open.
-/
namespace OMA.R_opg_domination_in_plane_triangulations_R1_H2_R2
open OMA.S_opg_domination_in_plane_triangulations

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 22 ≤ Fintype.card V →
    (∀ u : V, 5 ≤ (G.neighborSet u).ncard) →
    (∀ u w : V, u ≠ w → (G.neighborSet u ∩ G.neighborSet w).ncard ≤ 2) →
    ∀ (v : V) (R : Finset V), (∀ x, x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x) →
      10 < R.card ∧ ∀ x ∈ R, 3 ≤ (G.neighborSet x ∩ (R : Set V)).ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsTriangulation G →
    (∀ u : V, 5 ≤ (G.neighborSet u).ncard) →
    (∀ u w : V, u ≠ w → (G.neighborSet u ∩ G.neighborSet w).ncard ≤ 2) →
    ∀ (v : V) (R : Finset V), (∀ x, x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x) →
      (10 < R.card ∧ ∀ x ∈ R, 3 ≤ (G.neighborSet x ∩ (R : Set V)).ncard) →
        ∃ T : Finset V, (∀ x ∈ R, x ∈ T ∨ ∃ u ∈ T, G.Adj u x) ∧ 7*T.card ≤ 2*R.card

def H3 : Prop :=
  ∃ K : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    K ≤ Fintype.card V → IsTriangulation G → (∃ v, 7 ≤ (G.neighborSet v).ncard) →
    ((∃ u, (G.neighborSet u).ncard < 5) ∨
     (∃ u w, u ≠ w ∧ 2 < (G.neighborSet u ∩ G.neighborSet w).ncard) ∨
     (∀ v, 2*(G.neighborSet v).ncard+1+7*(Fintype.card V/4) < 2*Fintype.card V)) →
    ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_opg_domination_in_plane_triangulations_R1.H2 := by
  classical
  rintro h1 h2 ⟨K,h3⟩
  refine ⟨max K 22, fun V _ G hn ht hd => ?_⟩
  by_cases hm : ∀ u, 5 ≤ (G.neighborSet u).ncard
  swap
  · push Not at hm
    exact h3 V G (by omega) ht hd (Or.inl hm)
  by_cases hc : ∀ u w, u ≠ w → (G.neighborSet u ∩ G.neighborSet w).ncard ≤ 2
  swap
  · push Not at hc
    exact h3 V G (by omega) ht hd (Or.inr (Or.inl hc))
  by_cases he : ∀ v, 2*(G.neighborSet v).ncard+1+7*(Fintype.card V/4) < 2*Fintype.card V
  · exact h3 V G (by omega) ht hd (Or.inr (Or.inr he))
  push Not at he
  obtain ⟨v,hv⟩ := he
  let A := (G.neighborSet v).toFinset
  let R := Finset.univ \ insert v A
  have hr : ∀ x, x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x := by
    intro x; simp [R,A,SimpleGraph.mem_neighborSet,not_or]
  have hcard : R.card = Fintype.card V - ((G.neighborSet v).ncard + 1) := by
    rw [show R = Finset.univ \ insert v A by rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Finset.card_insert_of_notMem (by simp [A])]
    rw [← Set.ncard_coe_finset A]
    simp only [A, Set.coe_toFinset]
  obtain ⟨T,ht',hc'⟩ := h2 V G ht hm hc v R hr (h1 V G (by omega) hm hc v R hr)
  refine ⟨insert v T, fun x => ?_, ?_⟩
  · by_cases h : x ∈ R
    · rcases ht' x h with hx|⟨u,hu,ha⟩
      · exact Or.inl (Finset.mem_insert_of_mem hx)
      · exact Or.inr ⟨u,Finset.mem_insert_of_mem hu,ha⟩
    rw [hr] at h
    by_cases h' : x=v
    · exact Or.inl (by simp [h'])
    · exact Or.inr ⟨v,Finset.mem_insert_self _ _,by tauto⟩
  · have := Finset.card_insert_le v T
    omega

end OMA.R_opg_domination_in_plane_triangulations_R1_H2_R2
