import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1
import Mathlib

/-!
Strengthen the symmetric difference idea in desk note 1190404.
Two distinct certificates alone do not ensure that an omitted edge is
removable. A cut separating its endpoints can lose parity. Equal families
of closed cuts avoid that obstruction, and only one of the two even sets
needs a certificate.
The remaining case is rigidity of even certificates under these cuts.
For the digon case see the independent reduction in PR 251576.
-/
namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R2
open OMA.S_opg_black_and_white_cycle_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V),
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    ∀ A B : Finset E, (∀ v, Even (degIn src tgt A v)) →
    (∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
      Even ((Finset.univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    (∀ v, Even (degIn src tgt B v)) →
    (∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) ↔
      (∀ e ∈ B, src e ∈ S ↔ tgt e ∈ S)) →
    A ≠ B →
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V), Nonempty V →
    (∀ v, degIn src tgt Finset.univ v = 3) →
    ¬ (∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((src a = x ∧ tgt a = y) ∨ (src a = y ∧ tgt a = x)) ∧
      ((src b = y ∧ tgt b = z) ∨ (src b = z ∧ tgt b = y)) ∧
      ((src c = z ∧ tgt c = x) ∨ (src c = x ∧ tgt c = z))) →
    ¬ (∃ χ : V → Bool, ∀ e, χ (src e) ≠ χ (tgt e)) →
    (∀ A B : Finset E, (∀ v, Even (degIn src tgt A v)) →
    (∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
      Even ((Finset.univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    (∀ v, Even (degIn src tgt B v)) →
    (∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) ↔
      (∀ e ∈ B, src e ∈ S ↔ tgt e ∈ S)) →
      A = B) →
    ∀ P : Finset E → Prop, (∀ D, P D ↔
      ∃ A ⊆ D, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((D.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) →
    P Finset.univ →
    ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn src tgt W v)) ∧
      ∀ e ∈ W, P (Finset.univ.erase e)

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H2 := by
  intro switch rigid V E _ _ _ _ src tgt hv h3 ht hn P hp hf
  by_contra hno
  apply hno
  refine rigid V E src tgt hv h3 ht hn ?_ P hp hf
  intro A B ha hc hb he
  by_contra hne
  exact hno (switch V E src tgt P hp A B ha hc hb he hne)

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R2

