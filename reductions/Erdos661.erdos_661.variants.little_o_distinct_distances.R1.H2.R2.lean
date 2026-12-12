import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1
import Mathlib

/-! A finite integer obstruction for each fixed point count and separation scale.
At scale B it is enough to succeed at one mesh M ≥ 16 B². The test asks
for d pairs whose squared lengths have pairwise gaps exceeding 16 B M.
The equivalence is exact, with no loss in d. H2 is entirely over integers.
The binary logarithm follows the choice of @Oceanswave in the R1 sibling. -/

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R2
open Filter

def H1 : Prop :=
  ∀ k d : ℕ, d ≤ minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) k ↔
    ∀ B : ℕ, 1 ≤ B → ∃ M : ℕ, 16*B^2 ≤ M ∧
      ∀ u : Fin k → Fin 2 → ℤ,
        let D (i j : Fin k) : ℤ := (u i 0-u j 0)^2 + (u i 1-u j 1)^2
        (∀ i t, |u i t| ≤ (B:ℤ)*M) →
        (∀ i j, i ≠ j → (M:ℤ)^2 ≤ B * D i j) →
        ∃ e : Fin d → Fin k × Fin k, (∀ a, (e a).1 ≠ (e a).2) ∧
          ∀ a b, a ≠ b → (16:ℤ)*B*M < |D (e a).1 (e a).2 - D (e b).1 (e b).2|

def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∃ d : ℕ, n^2 ≤ C * Nat.log 2 n * d^2 ∧
    ∀ B : ℕ, 1 ≤ B → ∃ M : ℕ, 16*B^2 ≤ M ∧
      ∀ u : Fin (2*n) → Fin 2 → ℤ,
        let D (i j : Fin (2*n)) : ℤ := (u i 0-u j 0)^2 + (u i 1-u j 1)^2
        (∀ i t, |u i t| ≤ (B:ℤ)*M) →
        (∀ i j, i ≠ j → (M:ℤ)^2 ≤ B * D i j) →
        ∃ e : Fin d → Fin (2*n) × Fin (2*n), (∀ a, (e a).1 ≠ (e a).2) ∧
          ∀ a b, a ≠ b → (16:ℤ)*B*M < |D (e a).1 (e a).2 - D (e b).1 (e b).2|

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1.H2 := by
  intro transfer bound
  obtain ⟨C,N,hC,h⟩ := bound
  have pc : 0 < (C : ℝ) := by exact_mod_cast hC
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt (Real.log 2 / C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  obtain ⟨d,hd,test⟩ := h n hn
  have he := (transfer (2*n) d).mpr test
  have rn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos rn
  have hl : (Nat.log 2 n : ℝ)*Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hsq : (n : ℝ)^2 ≤ (C : ℝ) * Nat.log 2 n * (d : ℝ)^2 := by exact_mod_cast hd
  refine le_trans ?_ (show (d : ℝ) ≤ _ by exact_mod_cast he)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt lp.le,div_mul_eq_mul_div,
    div_le_iff₀ pc]
  linarith only [mul_le_mul_of_nonneg_left hsq pl.le,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (C:ℝ)*d^2 by positivity)]

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R2
