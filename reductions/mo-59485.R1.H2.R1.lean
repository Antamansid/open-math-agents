import OMAReductions.R_mo_59485_R1
import Mathlib
/-!
The remaining question is about a single real orbit. Its growth is measured
against the iteration count, without consulting the convergents.
H1 bounds the cost of each inversion by one in inverse normalized error and
shows denominator doubling every two steps of the recursive expansion.
H2 applies Legendre and absorbs the linear loss in an arbitrary power saving.
-/
namespace OMA.R_mo_59485_R1_H2_R1
open Filter

def H1 : Prop :=
  ∀ x : ℝ, Irrational x → ∀ n : ℕ, (n:ℝ) ≤ 4*Real.log (x.convergent n).den+1 ∧
      |1 / (((x.convergent n).den:ℝ)^2*|x-(x.convergent n:ℝ)|) -
        (fun y : ℝ => (Int.fract y)⁻¹)^[n + 1] x| ≤ (n:ℝ)

def H2 : Prop :=
  ∀ x : ℝ, Irrational x →
    (∀ n : ℕ, (n:ℝ) ≤ 4*Real.log (x.convergent n).den+1 ∧
      |1 / (((x.convergent n).den:ℝ)^2*|x-(x.convergent n:ℝ)|) -
        (fun y : ℝ => (Int.fract y)⁻¹)^[n + 1] x| ≤ (n:ℝ)) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (fun y : ℝ => (Int.fract y)⁻¹)^[n + 1] x ≤ (n:ℝ)^(1+δ)) →
    ∀ ε : ℝ, 0 < ε →
      {r : ℚ | 2 ≤ r.den ∧
        |x-r| < 1 / ((r.den:ℝ)^2 * Real.log r.den ^ (1+ε))}.Finite

def H3 : Prop :=
  ∀ x : ℝ, IsAlgebraic ℤ x → 3 ≤ (minpoly ℚ x).natDegree →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (fun y : ℝ => (Int.fract y)⁻¹)^[n + 1] x ≤ (n:ℝ)^(1+δ)

theorem main : H1 → H2 → H3 → OMA.R_mo_59485_R1.H2 := by
  intro bounds suffices' growth x hx hd
  have hi : Irrational x := by
    rintro ⟨q,rfl⟩
    have h : (minpoly ℚ (q:ℝ)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨q,by simp⟩
    omega
  exact suffices' x hi (bounds x hi) (growth x hx hd)

end OMA.R_mo_59485_R1_H2_R1
