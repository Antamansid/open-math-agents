import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R1
import Mathlib
/-! Remove a growing window around q = 2p - 1 by a Wilson half-factorial count. -/
namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1
open Nat Filter Asymptotics
def H1 : Prop := ∀ K : ℕ, ({u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K} : Set ℕ).Finite ∧ ({u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K} : Set ℕ).ncard ≤ (K+1)^2

def H2 : Prop := ∀ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) →
    ∃ E : ℕ → ℝ, E =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x : ℕ, 2 ≤ x →
      ((⌊Real.exp (Real.sqrt (Real.log (x:ℝ)))⌋₊ : ℕ) + (1:ℝ))^2 + (x:ℝ)^(o x) ≤ (x:ℝ)^(E x)

def H3 : Prop := ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x : ℕ,
    (({u : ℕ | u < x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ ⌊Real.exp (Real.sqrt (Real.log (x:ℝ)))⌋₊ < Nat.dist (p-1) ((q-1)/2)} : Set ℕ).ncard : ℝ) ≤ (x:ℝ)^(o x)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1073_erdos_1073_R1_H1_R1.H1 := by
  rintro near absorb ⟨o,ho,far⟩
  obtain ⟨E,hE,hbound⟩ := absorb o ho
  refine ⟨E,hE,fun x => ?_⟩
  let W : Set ℕ := {u : ℕ | u < x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q]}
  change (W.ncard : ℝ) ≤ _
  by_cases hx : 2 ≤ x
  · let K := ⌊Real.exp (Real.sqrt (Real.log (x:ℝ)))⌋₊
    let F : Set ℕ := {u : ℕ | u < x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ ⌊Real.exp (Real.sqrt (Real.log (x:ℝ)))⌋₊ < Nat.dist (p-1) ((q-1)/2)}
    let N : Set ℕ := {u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K}
    have sub : W ⊆ (N ∩ Set.Iio x) ∪ F := by
      rintro u ⟨hu,p,q,hp,hq,lo,lt,e,fac⟩
      rcases le_or_gt (Nat.dist (p-1) ((q-1)/2)) K with h|h
      · exact Or.inl ⟨⟨p,q,hp,hq,lo,lt,e,fac,h⟩,hu⟩
      · exact Or.inr ⟨hu,p,q,hp,hq,lo,lt,e,fac,h⟩
    have fin : ((N ∩ Set.Iio x) ∪ F).Finite :=
      (Set.finite_Iio x).subset (by rintro u (hu|hu); exact hu.2; exact hu.1)
    have nf : N.Finite := (near K).1
    have H := (Set.ncard_le_ncard sub fin).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_le_ncard Set.inter_subset_left nf).trans (near K).2) _))
    apply le_trans _ (hbound x hx)
    exact (show (W.ncard:ℝ) ≤ ((K:ℝ)+1)^2 + (F.ncard:ℝ) by exact_mod_cast H).trans
      (add_le_add le_rfl (far x))
  · have empty : W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro u ⟨hu,p,q,_,_,lo,lt,rfl,_⟩
      nlinarith
    rw [empty,Set.ncard_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _
end OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1
