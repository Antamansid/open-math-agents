import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1
import Mathlib

/-! A test for completing four matchings. The residual support consists
of the edges used fewer than twice. Its two-colorability is necessary
and sufficient for adding two matchings with the prescribed weights.
The remaining problem is to choose four matchings with that property. -/
namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H1_R1
open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → ∀ M : Fin 4 → K.Subgraph, (∀ i, (M i).IsPerfectMatching) →
    (∀ v w, K.Adj v w → (univ.filter (fun i => (M i).Adj v w)).card ≤ 2) →
    ((∃ A B : K.Subgraph, A.IsPerfectMatching ∧ B.IsPerfectMatching ∧
      ∀ v w, K.Adj v w → (if A.Adj v w then 1 else 0) +
        (if B.Adj v w then 1 else 0) + (univ.filter (fun i => (M i).Adj v w)).card = 2) ↔
      (∃ c : W → Bool, ∀ v w, K.Adj v w →
        (univ.filter (fun i => (M i).Adj v w)).card < 2 → c v ≠ c w))

def H2 : Prop := by
  classical
  exact ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → K.IsBridgeless →
    (∀ S : Finset W, 1 < S.card → S.card+1 < Fintype.card W →
      4 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card) →
    (∀ S : Finset W, 2 < S.card → S.card+2 < Fintype.card W →
      5 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card) →
    ∃ (M : Fin 4 → K.Subgraph) (c : W → Bool), (∀ i, (M i).IsPerfectMatching) ∧
      (∀ v w, K.Adj v w → (univ.filter (fun i => (M i).Adj v w)).card ≤ 2) ∧
      (∀ v w, K.Adj v w → (univ.filter (fun i => (M i).Adj v w)).card < 2 → c v ≠ c w)

theorem main : H1 → H2 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1.H1 := by
  intro complete choose W _ _ K _ cub bridge cut4 cut5
  obtain ⟨M,c,perf,cap,diff⟩ := choose K cub bridge cut4 cut5
  obtain ⟨A,B,hA,_,exactly⟩ := (complete K cub M perf cap).mpr ⟨c,diff⟩
  refine ⟨Fin.cons A M,?_,?_⟩
  · intro i
    exact Fin.cases hA (fun j => perf j) i
  intro v w adj
  have bound := exactly v w adj
  rw [card_filter,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [card_filter] at bound
  omega

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H1_R1

