import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1
import Mathlib

/-!
Prime-only formulation of the pair Fourier step.
H1 combines the already solved PNT-AP input R2.H2.R2.H1 (proof by
@yongukpark and @hoodbroskillson) with counts of pairs of ordinary primes.
Only the latter input is conjectural. No information on tuples of size
greater than two occurs in the counting assumption.

H2 transfers cardinal asymptotics to the two shifted logarithms, even
for arbitrary changing sets. H3 uses only weighted ordinary prime pairs,
the ancestor higher-power bound, PNT-AP and discrete Parseval.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2

open Filter Finset ArithmeticFunction
open scoped Topology

def H1 : Prop :=
  (∀ (W : ℕ), 0 < W → ∀ (a : ZMod W), IsUnit a →
    Tendsto (fun N : ℕ =>
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n)
      atTop (𝓝 1)) ∧
  ∀ a b : ℕ, a ≠ b → Even a → Even b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ r : ZMod W, IsUnit (r + (a : ZMod W)) → IsUnit (r + (b : ZMod W)) →
      ∃ C : ℝ, |((W.totient : ℝ) ^ 2 / (W : ℝ) * C - 1)| < ε ∧
        Tendsto (fun N : ℕ =>
          ((((Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) *
            Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 C)

def H2 : Prop :=
  ∀ (T : ℕ → Finset ℕ), (∀ N, T N ⊆ Ioc 0 N) → ∀ (a b : ℕ) (C : ℝ),
    Tendsto (fun N : ℕ => ((T N).card : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ))
      atTop (𝓝 C) →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ T N, Real.log (n + a : ℕ) * Real.log (n + b : ℕ)) / (N : ℝ))
      atTop (𝓝 C)

def H3 : Prop :=
  (∀ (W : ℕ), 0 < W → ∀ (a : ZMod W), IsUnit a →
    Tendsto (fun N : ℕ =>
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n)
      atTop (𝓝 1)) →
  ∀ (W : ℕ), 0 < W → ∀ (r : ZMod W) (a b : ℕ),
    IsUnit (r + (a : ZMod W)) → IsUnit (r + (b : ZMod W)) → ∀ C : ℝ,
    Tendsto (fun N : ℕ =>
      (∑ n ∈ (((Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)).filter (fun n => (n + a).Prime ∧ (n + b).Prime)),
        Real.log (n + a : ℕ) * Real.log (n + b : ℕ)) / (N : ℝ)) atTop (𝓝 C) →
    Tendsto (fun N : ℕ =>
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.range (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + a) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + b) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) atTop (𝓝 (((W.totient : ℝ) ^ 2 / (W : ℝ) * C - 1 : ℝ) : ℂ))

theorem main : H1 → H2 → H3 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.H1 := by
  rintro ⟨hp, hcount⟩ hlog hfour k m hm he hi _ i j hij ε hε
  have ha (l) : Even (m l) := by
    by_cases h : l = 0
    · simp [h,hm]
    exact he l h
  filter_upwards [hcount (m i) (m j) (hi.ne hij) (ha i) (ha j) ε hε] with s hs
  intro W r hr
  obtain ⟨C, hC, hc⟩ := hs r (hr i) (hr j)
  let T := fun N : ℕ => (((Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)).filter (fun n => (n + m i).Prime ∧ (n + m j).Prime))
  have hw := hlog T (fun _ => (filter_subset _ _).trans (filter_subset _ _)) (m i) (m j) C hc
  have h := hfour hp W (OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s) r (m i) (m j) (hr i) (hr j) C hw
  exact h.norm.eventually (gt_mem_nhds (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC))

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R2
