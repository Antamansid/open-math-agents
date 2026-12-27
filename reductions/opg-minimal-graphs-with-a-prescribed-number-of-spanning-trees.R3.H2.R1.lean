import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3
import Mathlib

/-! A criterion on composites independent of the prime regime.
The bounded error in H1 absorbs small terminal factors. A large
prime can be removed with one companion unless there are only
two or three prime factors in total, counted with multiplicity. -/

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1

open Filter OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ,
    (∀ p q : ℕ, p.Prime → q.Prime → B ≤ p*q →
      (α (p*q) : ℝ) ≤ ε * Real.log (p*q : ℕ)) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → B ≤ p*q*r →
      (α (p*q*r) : ℝ) ≤ ε * Real.log (p*q*r : ℕ)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n → ¬ n.Prime →
      (α n : ℝ) ≤ ε * Real.log n + C

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B ≤ p*q →
    (α (p*q) : ℝ) ≤ ε * Real.log (p*q : ℕ)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → B ≤ p*q*r →
    (α (p*q*r) : ℝ) ≤ ε * Real.log (p*q*r : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3.H2 := by
  intro peel pairs triples c hc
  obtain ⟨A,hA⟩ := pairs (c/2) (by positivity)
  obtain ⟨B,hB⟩ := triples (c/2) (by positivity)
  obtain ⟨C,_,bound⟩ := peel (c/2) (by positivity) (max A B)
    (fun p q hp hq h => hA p q hp hq ((le_max_left _ _).trans h))
    (fun p q r hp hq hr h => hB p q r hp hq hr ((le_max_right _ _).trans h))
  have grows : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,grows.eventually_ge_atTop (C/(c/2))] with n hn h
  intro composite
  have cap : C ≤ Real.log n * (c/2) := (div_le_iff₀ (by positivity : 0 < c/2)).mp h
  linarith only [cap,bound n hn composite]

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1
