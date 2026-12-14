import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2
import Mathlib

/-!
A countable continuous test family for the character-sum statement.
Centering at zero keeps each test bounded on the entire real line.
No a priori trace bound or endpoint atom estimate is required.
-/

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1
open Filter Real SatoTateConjecture

def H1 : Prop :=
  ∀ (S : ℕ → Finset ℕ) (u : ℕ → ℝ) (F : ℝ → ℝ), Continuous F →
    (∀ q : ℚ, Tendsto (fun n =>
        (∑ p ∈ S n, (max ((q:ℝ)-u p) 0 - max (-u p) 0)) / ((S n).card:ℝ)) atTop
      (nhds (∫ x in (0:ℝ)..(q:ℝ), F x))) →
    ∀ a b : ℝ, a ≤ b →
    Tendsto (fun n =>
      (((S n).filter (fun p => a ≤ u p ∧ u p ≤ b)).card:ℝ) / (S n).card)
      atTop (nhds (F b - F a))

def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ∉ cmJInvariants →
    ∀ q : ℚ, Tendsto (fun N : ℕ =>
      (∑ p ∈ Nat.primesBelow N,
        let t : ℝ := if hp : p.Prime then
          (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
            (2 * √(p : ℝ))
        else 0
        max ((q:ℝ)-t) 0 - max (-t) 0) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds (∫ x in (0:ℝ)..(q:ℝ), satoTateCDF x))

theorem main : H1 → H2 → OMA.R_SatoTateConjecture_satoTate_conjecture_R2.H2 := by
  intro criterion arithmetic A B hdisc hcm a b _ hab _
  let u (p : ℕ) : ℝ := if hp : p.Prime then
      (-((∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) : ℤ) : ℝ)) /
        (2 * √(p : ℝ))
    else 0
  have hc : Continuous satoTateCDF := by
    unfold satoTateCDF
    fun_prop
  exact criterion Nat.primesBelow u satoTateCDF hc (arithmetic A B hdisc hcm) a b hab

end OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1
