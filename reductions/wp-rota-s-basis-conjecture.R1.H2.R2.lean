import OMAReductions.R_wp_rota_s_basis_conjecture_R1
import Mathlib

/-!
Separate the known rank-three case (Chan, 1995) from higher ranks.
For rank three the bases may even overlap. A finite exchange argument
for this case accompanies this reduction. No claim for general rank.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R1_H2_R2

def H1 : Prop :=
  ∀ M : Matroid ℕ, M.eRank = 3 →
    ∀ B : Fin 3 → Set ℕ, (∀ i, M.IsBase (B i)) →
      ∃ A : Fin 3 → Fin 3 → ℕ, (∀ i, Set.range (A i) = B i) ∧
        ∀ j, M.IsBase (Set.range fun i => A i j)

def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), 4 ≤ n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
      ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
        ∀ j, M.IsBase (Set.range fun i => A i j)

theorem main : H1 → H2 → OMA.R_wp_rota_s_basis_conjecture_R1.H2 := by
  intro three rest M n hn hr B hb hd
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    exact three M (by simpa using hr) B hb
  · exact rest M n h hr B hb hd

end OMA.R_wp_rota_s_basis_conjecture_R1_H2_R2

