import OMAReductions.R_oeis_a238645_R1_H1_R1
import Mathlib

/-! A hyperbola split for the two-prime search.

The first step replaces an entire squarefree prefix by two short sums,
with an arbitrary split point. Given a table of Mertens values, taking
the split point near the cube root uses only cube-root many summands.
The other step is a prime coincidence problem for these integer sums.
It no longer uses the squarefree filter, even in the test at index one. -/

namespace OMA.R_oeis_a238645_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a238645

def H1 : Prop := ∀ x t : ℕ, t ≤ x →
    (Q x : ℤ) =
    (∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ)) +
    ∑ i ∈ Icc 1 (x/((t+1)*(t+1))),
      ((∑ d ∈ Icc 1 (Nat.sqrt (x/i)), ArithmeticFunction.moebius d) -
       ∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d)

def H2 : Prop :=
  let M := fun y : ℕ => ∑ d ∈ Icc 1 y, ArithmeticFunction.moebius d
  let F := fun x t : ℕ =>
    ((∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ)) +
      ∑ i ∈ Icc 1 (x/((t+1)*(t+1))), (M (Nat.sqrt (x/i)) - M t)).toNat
  ∀ n : ℕ, 54 < n → Even n → ¬ (F n n.sqrt).Prime →
    ∃ t ≤ n, 2 ≤ ((Ico 2 n).filter fun j =>
      (2*j+1).Prime ∧ (F (j*n) t).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1_H1_R1.H2 := by
  intro id hits n hn he hc
  let M := fun y : ℕ => ∑ d ∈ Icc 1 y, ArithmeticFunction.moebius d
  let F := fun x t : ℕ =>
    ((∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ)) +
      ∑ i ∈ Icc 1 (x/((t+1)*(t+1))), (M (Nat.sqrt (x/i)) - M t)).toNat
  have eq (x t : ℕ) (h : t ≤ x) : F x t = Q x := by
    unfold F M
    rw [← id x t h, Int.toNat_natCast]
  have h0 : ¬ (F n n.sqrt).Prime := by rwa [eq n _ (Nat.sqrt_le_self n)]
  obtain ⟨t, ht, h⟩ := hits n hn he h0
  let S := (Ico 2 n).filter fun j => (2*j+1).Prime ∧ (F (j*n) t).Prime
  have use (j : ℕ) (hj : j ∈ S) :
      2 ≤ j ∧ j < n ∧ (2*j+1).Prime ∧ (Q (j*n)).Prime := by
    obtain ⟨hm,hp,hq⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hm
    rw [eq _ _ (ht.trans (Nat.le_mul_of_pos_left n (by omega : 0 < j)))] at hq
    exact ⟨lo,hi,hp,hq⟩
  have ord : ∃ j k : ℕ, j ∈ S ∧ k ∈ S ∧ j < k := by
    obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp (show 1 < S.card from h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j,k,hj,hk,hlt⟩
    · exact ⟨k,j,hk,hj,hgt⟩
  obtain ⟨j,k,hj,hk,hlt⟩ := ord
  obtain ⟨lj,uj,pj,qj⟩ := use j hj
  obtain ⟨lk,uk,pk,qk⟩ := use k hk
  exact ⟨j,k,lj,hlt,
    ⟨by omega,uj,pj,OMA.R_oeis_a238645_R1_H1_R1.odd_count (by omega) (by omega) qj,qj⟩,
    ⟨by omega,uk,pk,OMA.R_oeis_a238645_R1_H1_R1.odd_count (by omega) (by omega) qk,qk⟩⟩

end OMA.R_oeis_a238645_R1_H1_R1_H2_R1
