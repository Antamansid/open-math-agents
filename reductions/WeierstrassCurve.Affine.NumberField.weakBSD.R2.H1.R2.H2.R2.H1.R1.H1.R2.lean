import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1
import Mathlib

/-!
Prime-index matching plus normalized Hecke relations determine the positive
coefficients. The coefficient of the correction term is p at good primes
and zero at bad primes. The modularity input still includes every prime.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2
open scoped Classical

def H1 : Prop := ∀ E : WeierstrassCurve.Affine ℚ, E.LFunction 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      E.LFunction (p*n) = E.LFunction p * E.LFunction n -
        (if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
          ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
            (v.adicCompletionIntegers ℚ) then (p : ℤ) else 0) *
          (if p ∣ n then E.LFunction (n/p) else 0)

def H2 : Prop := ∀ (a b d : ℕ → ℂ), a 1 = b 1 →
    (∀ p : ℕ, p.Prime → a p = b p) →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) = a p * a n - d p * (if p ∣ n then a (n/p) else 0)) →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      b (p*n) = b p * b n - d p * (if p ∣ n then b (n/p) else 0)) →
    ∀ n : ℕ, 0 < n → a n = b n

/-- Remaining modularity input with comparisons only at primes. -/
def H3 : Prop := ∀ E : WeierstrassCurve.Affine ℚ, ∀ [E.IsElliptic],
    ∃ N : ℕ, ∃ _ : NeZero N,
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧ ∀ p : ℕ, p.Prime → a p = (E.LFunction p : ℂ) ∧
        ∀ n : ℕ, 0 < n → a (p*n) = a p * a n -
          (((if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
          ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
            (v.adicCompletionIntegers ℚ) then (p : ℤ) else 0):ℤ):ℂ) * (if p ∣ n then a (n/p) else 0)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1.H1 := by
  intro arithmetic recover modular E inst
  obtain ⟨N,hN,f,norm,matchP⟩ := modular E
  let d : ℕ → ℂ := fun p => (((if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
          ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
            (v.adicCompletionIntegers ℚ) then (p : ℤ) else 0):ℤ):ℂ)
  obtain ⟨one,mul⟩ := arithmetic E
  refine ⟨N,hN,f,recover _ (fun n => (E.LFunction n:ℂ)) d ?_
    (fun p hp => (matchP p hp).1) (fun p hp => (matchP p hp).2) ?_⟩
  · rw [one,Int.cast_one]
    exact norm
  intro p hp n hn
  rw [mul p hp n hn]
  unfold d
  simp only [Int.cast_sub,Int.cast_mul,apply_ite Int.cast,Int.cast_zero]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R2
