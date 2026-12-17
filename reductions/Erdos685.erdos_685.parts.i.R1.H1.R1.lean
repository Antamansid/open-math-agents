import OMAReductions.R_Erdos685_erdos_685_parts_i_R1

/-!
For p ≤ k the count of multiples in k consecutive integers differs
from k/p by less than one. For p > k the count is exactly the indicator
that p divides the binomial coefficient. Thus one fixed additive function
suffices at all scales. H3 concerns the ordinary short averages of omega,
with an additive o(1) tolerance on the mean, without a moving prime cutoff.
-/
open Filter Erdos685
open scoped ArithmeticFunction.omega

namespace OMA.R_Erdos685_erdos_685_parts_i_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, k < n →
    |(ω (n.choose k) : ℝ) - (k:ℝ) * primeRecipSum k n -
      ((∑ m ∈ Finset.Ioc (n-k) n, (ω m : ℝ)) - (k:ℝ) * primeRecipSum 0 n)| ≤
        2 * Nat.primeCounting k

def H2 : Prop :=
  ∀ ε > (0:ℝ), ε < 1 → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n:ℝ)^ε < (k:ℝ) → (k:ℝ) ≤ (n:ℝ)^(1-ε) →
      ε/8 ≤ primeRecipSum k n ∧ (Nat.primeCounting k:ℝ) ≤ δ*k

def H3 : Prop :=
  ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n:ℝ)^ε < (k:ℝ) → (k:ℝ) ≤ (n:ℝ)^(1-ε) →
      (∑ m ∈ Finset.Ioc (n-k) n, (ω m : ℝ)) ≤
        (k:ℝ) * (primeRecipSum 0 n + δ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos685_erdos_685_parts_i_R1.H1 := by
  intro finite_bound scale mean ε hε δ hδ
  let η := min ε (1/2)
  have he : 0 < η := lt_min hε (by norm_num)
  have hu : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη : η ≤ ε := min_le_left _ _
  let τ := δ*η/24
  have ht : 0 < τ := by unfold τ;positivity
  filter_upwards [scale η he hu τ ht,mean η he τ ht,eventually_ge_atTop 2] with n hs hm hn
  intro k hk hk'
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have h₁ := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn'.le hη) hk
  have h₂ : (k:ℝ) ≤ (n:ℝ)^(1-η) :=
    hk'.trans (Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith))
  have hkn : k < n := by
    have := h₂.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith : 1-η < 1))
    rw [Real.rpow_one] at this
    exact_mod_cast this
  obtain ⟨hl,hr⟩ := hs k h₁ h₂
  have hq := (abs_le.mp (finite_bound n k hkn)).2
  have ha := hm k h₁ h₂
  have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ δ*(k:ℝ) by positivity)
  unfold τ at hr ha
  linarith only [hq,ha,hr,hmul]

end OMA.R_Erdos685_erdos_685_parts_i_R1_H1_R1
