import OMAReductions.R_mo_177894_R1
import Mathlib

/-!
For any tournament with domination number k, failure to extend a set
of k-1 vertices forces its uncovered set to dominate the entire tournament.
Indeed any last choice must itself be beaten by an uncovered vertex.
The terminal lower bound k propagates back through every intermediate
set by tournament averaging. With c ≥ 1 places left, the threshold for
failure rises from 2^(c+1)-1 to (k+1)*2^(c-1)-1 when k > 3.

For example, the Paley tournament of order 19 has domination number 4.
A triple leaving three vertices uncovered is settled by this test, even
though the induced tournament on those three vertices could be cyclic.
-/

namespace OMA.R_mo_177894_R1_H2_R1
open OMA.S_mo_177894 Finset
open scoped Classical

/-- The ambient domination number controls every incomplete set. -/
def H1 : Prop := ∀ {n k : ℕ} (E : Fin n → Fin n → Prop),
  IsTournament E → HasDominationNumber E k →
  ∀ r : ℕ, ∀ A : Finset (Fin n), A.card + r + 1 = k →
    (¬ ∃ D : Finset (Fin n), A ⊆ D ∧ D.card = k ∧ Dominates E D) →
    (k+1) * 2^r ≤ (univ.filter (fun w : Fin n => w ∉ A ∧ ∀ u ∈ A, ¬ E u w)).card+1

/-- It suffices to handle sets whose every proper enlargement below k
also has the large uncovered set required by the ambient bound. -/
def H2 : Prop := ∃ c N : ℕ, 0 < c ∧ ∀ k n : ℕ, c ≤ k → N ≤ n → ∀ E : Fin n → Fin n → Prop,
    IsTournament E → HasDominationNumber E k → IsMinimumOrder (n := n) k →
    (∃ u v, (univ.filter (E u)).card ≠ (univ.filter (E v)).card) →
    (∀ v, ∃ T : Finset (Fin n), v ∈ T ∧ T.card = k ∧ Dominates E T ∧
      ∀ x ∈ T, x ≠ v → E v x) →
    ∀ U : Finset (Fin n), U.card = k-c →
      (∃ a ∈ U, ∃ b ∈ U, ∃ d ∈ U, E a b ∧ E b d ∧ E d a) →
      2^(c+1) ≤ (univ.filter (fun w : Fin n => w ∉ U ∧ ∀ u ∈ U, ¬ E u w)).card+1 →
      (∃ D : Finset (Fin n), D.card = k ∧ Dominates E D ∧
        ∀ a ∈ D, a ∉ U → ∀ b ∈ U, b ∉ D → ∃ w, w ≠ b ∧ ¬ E b w ∧
          w ∉ D.erase a ∧ ∀ d ∈ D.erase a, ¬ E d w) →
      (∀ A : Finset (Fin n), U ⊆ A → A.card < k →
        (k+1) * 2^(k-1-A.card) ≤
          (univ.filter (fun w : Fin n => w ∉ A ∧ ∀ u ∈ A, ¬ E u w)).card+1) →
      ∃ D : Finset (Fin n), U ⊆ D ∧ D.card = k ∧ Dominates E D

theorem main : H1 → H2 → OMA.R_mo_177894_R1.H2 := by
  rintro lower ⟨c,N,_,rest⟩
  refine ⟨c,N,?_⟩
  intro k n ck hn E ht hd hm irr root U size triangle many exch
  by_contra fail
  apply fail
  apply rest k n ck hn E ht hd hm irr root U size triangle many exch
  intro A hU hA
  apply lower E ht hd _ A (by omega)
  rintro ⟨D,hD,hk,dom⟩
  exact fail ⟨D,hU.trans hD,hk,dom⟩

end OMA.R_mo_177894_R1_H2_R1
