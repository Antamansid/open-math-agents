import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1
import Mathlib

/-! Amplification by products of rooted digraphs.

Give every arc one of two colors. Count the vertices reached from a root
in the first color that can also return to it in the second color.
It is enough to get a set of size n^(1-o(1)) in the uniform sense of H2.
No spanning requirement, uniqueness of parents or constant fraction is needed.

H1 amplifies a failure on n vertices to an upper bound (n-1)^t on n^t
vertices. Each vertex of the outer graph is replaced by a fresh copy
of the inner graph. Only roots communicate between different copies.
The width and coloring restrictions are not needed in this construction. -/

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1
open Finset Relation
open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1

lemma grow (a b : ℕ) : ∃ t : ℕ, 0 < t ∧ a * b^t < (b+1)^t := by
  by_cases hb : b = 0
  · exact ⟨1,by decide,by simp [hb]⟩
  have aux (n : ℕ) : (b+n)*b^n ≤ b*(b+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_right (b+1) ih, Nat.zero_le (n*b^n)]
  let t := a*b+1
  refine ⟨t,by unfold t; omega,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
  refine lt_of_lt_of_le ?_ (aux t)
  rw [← mul_assoc, mul_comm b a]
  exact Nat.mul_lt_mul_of_pos_right (by unfold t; omega) (by positivity)

def H1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (D : Digraph V) (u : V), IsArcStrong D k →
    (¬ ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C) →
    ∀ t : ℕ, ∃ (W : Type) (_inst : Fintype W) (E : Digraph W) (r : W),
      Fintype.card W = (Fintype.card V)^t ∧ IsArcStrong E k ∧
      ∀ (c : W → W → Bool) (S : Finset W),
        (∀ x ∈ S, ReflTransGen (fun i j => E.Adj i j ∧ c i j = true) r x ∧
          ReflTransGen (fun i j => E.Adj i j ∧ c i j = false) x r) →
        S.card ≤ (Fintype.card V - 1)^t

def H2 : Prop :=
  ∃ k : ℕ, ∀ b : ℕ, ∃ M : ℕ, ∀ (W : Type) [Fintype W] (E : Digraph W) (r : W),
    IsArcStrong E k → ∃ (c : W → W → Bool) (S : Finset W),
      (∀ x ∈ S, ReflTransGen (fun i j => E.Adj i j ∧ c i j = true) r x ∧
        ReflTransGen (fun i j => E.Adj i j ∧ c i j = false) x r) ∧
      (Fintype.card W)^b ≤ M * S.card^(b+1)

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.H1 := by
  rintro amp ⟨k,weak⟩
  refine ⟨k,?_⟩
  intro V inst D w hw hs _ u
  have hk : IsArcStrong D k := fun T ht => hs T (ht.trans_le hw)
  let a := Fintype.card V - 1
  have hn : Fintype.card V = a+1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨u⟩)
    unfold a
    omega
  by_contra fail
  obtain ⟨b,_,h⟩ := grow a a
  obtain ⟨M,hm⟩ := weak b
  rw [← pow_succ'] at h
  obtain ⟨t,ht,ht'⟩ := grow M (a^(b+1))
  obtain ⟨W,instW,E,r,card,strong,cap⟩ := amp k V D u hk fail t
  obtain ⟨c,S,hit,lb⟩ := hm W E r strong
  have le : S.card ≤ a^t := cap c S hit
  rw [card,hn,← pow_mul, mul_comm t b,pow_mul] at lb
  have hle : (a+1)^b ≥ a^(b+1)+1 := h
  apply ht'.not_ge
  refine le_trans (Nat.pow_le_pow_left hle t) (lb.trans ?_)
  rw [← pow_mul, mul_comm (b+1) t, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1
