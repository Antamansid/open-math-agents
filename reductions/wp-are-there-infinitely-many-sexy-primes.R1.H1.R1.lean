import OMAReductions.R_wp_are_there_infinitely_many_sexy_primes_R1

/-!
The squarefree prime progression sum is approximated by a local-density
model at the given cutoff. Convergence of the local model is a separate
arithmetic statement about Möbius sums and does not involve prime progressions.
-/

namespace OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R1

open Filter Finset
open scoped Topology

/-- Distribution estimate with the squarefree condition incorporated in
the density by the sum over square divisors. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)) / N -
    (-∑ d ∈ range (⌊Real.sqrt N / (Real.log N) ^ 20⌋₊ + 1),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d *
        (∑' e : ℕ, if (d * e).Coprime 6 then
          (ArithmeticFunction.moebius e : ℝ) / (Nat.lcm d (e ^ 2)).totient else 0)))
    atTop (𝓝 0)

/-- Arithmetic convergence of the local-density model. -/
def H2 : Prop :=
  ∃ C : ℝ, 2 < C ∧
    Tendsto (fun D : ℕ =>
      -∑ d ∈ range (D + 1), (ArithmeticFunction.moebius d : ℝ) * Real.log d *
        (∑' e : ℕ, if (d * e).Coprime 6 then
          (ArithmeticFunction.moebius e : ℝ) / (Nat.lcm d (e ^ 2)).totient else 0))
      atTop (𝓝 C)

private theorem cutoff_tendsto :
    Tendsto (fun N : ℕ => ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊) atTop atTop := by
  have hx : Tendsto (fun x : ℝ => Real.sqrt x / (Real.log x) ^ 20) atTop atTop := by
    refine ((tendsto_exp_mul_div_rpow_atTop 20 (1/2) (by norm_num)).comp
      Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm (1/2 : ℝ)]
  exact tendsto_nat_floor_atTop.comp (hx.comp tendsto_natCast_atTop_atTop)

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_sexy_primes_R1.H1 := by
  intro hApprox ⟨C,hC,hModel⟩
  have hM := hModel.comp cutoff_tendsto
  have h := hApprox.add hM
  simp only [zero_add, Function.comp_apply, sub_add_cancel] at h
  filter_upwards [h (Ioi_mem_nhds hC), eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have hpos' : 0 < (N : ℝ) := by exact_mod_cast hpos
  exact ((lt_div_iff₀ hpos').mp hN).le

end OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R1
