import OMAReductions.R_OeisA115366_conjecture_R3

import Mathlib

/-! Certified bounds for the accelerated discriminant-five factors. -/
namespace FiveFactors
open Filter Finset
open scoped Topology
theorem enclosed (g u : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (lo : a ≤ g N) (hi : u N ≤ b)
    (step : ∀ n : ℕ, N ≤ n → g n ≤ g (n+1) ∧ u (n+1) ≤ u n ∧ g n ≤ u n) :
    ∃ c : ℝ, Tendsto g atTop (𝓝 c) ∧ a ≤ c ∧ c ≤ b := by
  let f := fun k : ℕ => g (k+N)
  have mon : Monotone f := monotone_nat_of_le_succ fun k => by
    unfold f
    rw [show k+1+N=k+N+1 by omega]
    exact (step _ (by omega)).1
  have anti : Antitone (fun k : ℕ => u (k+N)) := antitone_nat_of_succ_le fun k => by
    rw [show k+1+N=k+N+1 by omega]
    exact (step _ (by omega)).2.1
  have m (k : ℕ) : f k ≤ b := by
    have H := anti (Nat.zero_le k)
    change u (k+N) ≤ u (0+N) at H
    rw [zero_add] at H
    exact (step _ (by omega : N ≤ k+N)).2.2.trans (H.trans hi)
  have bd : BddAbove (Set.range f) := ⟨b,by rintro _ ⟨k,rfl⟩;exact m k⟩
  refine ⟨⨆ i, f i,(tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup mon bd),
    lo.trans ?_,ciSup_le m⟩
  simpa only [f,zero_add] using le_ciSup bd 0

def rationalBlock (i : ℕ) : ℚ :=
  1/(5*(i:ℚ)+1) - 1/(5*(i:ℚ)+2) - 1/(5*(i:ℚ)+3) + 1/(5*(i:ℚ)+4)

def sumQ : ℕ → ℚ
  | 0 => 0
  | n+1 => sumQ n + rationalBlock n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem checkSum : (43040/100000 : ℚ) ≤ sumQ 64 ∧ sumQ 64 + 1/(50*64^2) ≤ 43042/100000 := by
  decide +kernel

noncomputable def block (i : ℕ) : ℝ :=
  1/(5*(i:ℝ)+1) - 1/(5*(i:ℝ)+2) - 1/(5*(i:ℝ)+3) + 1/(5*(i:ℝ)+4)

theorem tail (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ block i ∧ block i + 1/(50*((i:ℝ)+1)^2) ≤ 1/(50*(i:ℝ)^2) := by
  have pos : 0 < (i:ℝ) := by exact_mod_cast hi
  unfold block
  constructor
  · field_simp
    ring_nf
    positivity
  field_simp
  ring_nf
  linarith [pow_nonneg pos.le 2,pow_nonneg pos.le 3,pow_nonneg pos.le 4,pow_nonneg pos.le 5]

theorem limitL : ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        (1/(5*(i:ℝ)+1) - 1/(5*(i:ℝ)+2) - 1/(5*(i:ℝ)+3) + 1/(5*(i:ℝ)+4))) atTop (nhds L) ∧
    0.43040 ≤ L ∧ L ≤ 0.43042 := by
  let S := fun n => ∑ i ∈ range n, block i
  have E (n : ℕ) : S n = (sumQ n:ℝ) := by
    induction n with
    | zero => simp [S,sumQ]
    | succ n ih =>
      rw [show S (n+1) = S n + block n from sum_range_succ _ _,ih,sumQ]
      simp [block,rationalBlock]
  let U := fun n => S n + 1/(50*(n:ℝ)^2)
  have init : 0.43040 ≤ S 64 ∧ U 64 ≤ 0.43042 := by
    unfold U
    rw [E]
    have H := checkSum
    have X : (43040/100000 : ℝ) ≤ (sumQ 64:ℝ) ∧
        (sumQ 64:ℝ) + 1/(50*64^2) ≤ 43042/100000 := by
      exact ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr H.1,by simpa using (Rat.cast_le (K := ℝ)).mpr H.2⟩
    norm_num at X ⊢
    exact X
  refine enclosed S U 64 _ _ init.1 init.2 ?_
  intro n hn
  have T := tail n (by omega)
  have eq : S (n+1) = S n + block n := sum_range_succ _ _
  unfold U
  rw [eq,Nat.cast_succ]
  exact ⟨by linarith [T.1],by linarith [T.2],le_add_of_nonneg_right (by positivity)⟩

end FiveFactors

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R3.H2 := FiveFactors.limitL
