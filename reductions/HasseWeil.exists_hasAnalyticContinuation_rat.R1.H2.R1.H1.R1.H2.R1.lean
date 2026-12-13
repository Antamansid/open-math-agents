import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1
import Mathlib

/-! Reconstruction from congruences in one fixed integral family.
Both the modulus and the combination can change with each prefix. -/
namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H2_R1

open IsDedekindDomain NumberField WeierstrassCurve

def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ b : ℕ → ℤ,
    (∃ d : ℕ, ∃ f : Fin d → CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ A : ℕ → Fin d → ℤ,
        (∀ i n, 1 ≤ n → (UpperHalfPlane.qExpansion 1 (f i)).coeff n = (A n i : ℂ)) ∧
        ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∃ z : Fin d → ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ B →
          (m : ℤ) ∣ (∑ i, z i * A n i) - b n) →
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (b n : ℂ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∃ (p : HeightOneSpectrum (RingOfIntegers ℚ)) (W : WeierstrassCurve (p.adicCompletion ℚ)),
      (∃ C : VariableChange (p.adicCompletion ℚ), C • E.baseChange (p.adicCompletion ℚ) = W) ∧
      W.IsMinimal (p.adicCompletionIntegers ℚ) ∧ W.HasAdditiveReduction (p.adicCompletionIntegers ℚ)) →
    ∃ N : ℕ, 0 < N ∧
      ∃ d : ℕ, ∃ f : Fin d → CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ A : ℕ → Fin d → ℤ,
        (∀ i n, 1 ≤ n → (UpperHalfPlane.qExpansion 1 (f i)).coeff n = (A n i : ℂ)) ∧
        ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∃ z : Fin d → ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ B →
          (m : ℤ) ∣ (∑ i, z i * A n i) - E.LFunction n

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1.H2 := by
  intro reconstruct localData E _ bad
  obtain ⟨N,pos,h⟩ := localData E bad
  exact ⟨N,pos,reconstruct N pos (fun n => E.LFunction n) h⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H2_R1
