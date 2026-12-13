import OMAReductions.R_Erdos218_erdos_218_variants_ge_R1_H1_R2
import Mathlib
/-! Pair bias from the parity of triples, with a stable positional
tie break and an explicit uniform remainder after a finite number
of scales. -/
namespace TripleParity
open Filter Finset

noncomputable def s (x y : ℕ) := if x ≤ y then (1:ℝ) else -1

theorem signs (x y z : ℕ) :
    s x y * s y z * s x z = s x y+s y z-s x z := by
  unfold s
  split_ifs <;> first | norm_num1; done | omega

variable (g : ℕ → ℕ)

noncomputable def edge (h i : ℕ) := s (g i) (g (i+h))
noncomputable def B (h N : ℕ) := ∑ i ∈ range N, edge g h i
noncomputable def C (h N : ℕ) :=
  ∑ i ∈ range N, s (g i) (g (i+h))*s (g (i+h)) (g (i+2*h))*s (g i) (g (i+2*h))

theorem bound (h a N : ℕ) : |∑ i ∈ range N, edge g h (a+i)| ≤ (N:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have one (i) : |edge g h i|=1 := by unfold edge s;split <;> norm_num
  simp [one]

theorem boundary (h N : ℕ) :
    |2*B g h N-B g (2*h) N-C g h N| ≤ 2*(h:ℝ) := by
  have perm : C g h N=B g h N+(∑ i ∈ range N, edge g h (h+i))-B g (2*h) N := by
    unfold C B
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [signs]
    unfold edge
    rw [show h+i+h=i+2*h by omega,Nat.add_comm h i]
  have slide : B g h N+(∑ i ∈ range h, edge g h (N+i)) =
      B g h h+(∑ i ∈ range N, edge g h (h+i)) := by
    unfold B
    rw [← sum_range_add,← sum_range_add,Nat.add_comm N h]
  rw [perm]
  have e := bound g h 0 h
  simp only [zero_add] at e
  change |B g h h| ≤ (h:ℝ) at e
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,
    (abs_le.mp (bound g h N h)).1,(abs_le.mp (bound g h N h)).2]

theorem local_step (h N : ℕ) :
    2 * |B g h N| ≤ |B g (2*h) N|+|C g h N|+2*(h:ℝ) := by
  have e := abs_le.mp (boundary g h N)
  have f := abs_le.mp (le_refl |B g (2*h) N|)
  have a := abs_le.mp (le_refl |C g h N|)
  rw [show 2 * |B g h N| = |2*B g h N| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]]
  apply abs_le.mpr
  constructor <;> linarith

theorem truncate (N J j : ℕ) {M : ℝ} (pos : 0 ≤ M)
    (test : ∀ i : ℕ, i < J → |C g (2^(j+i)) N| ≤ M) :
    |B g (2^j) N| ≤ (1/2:ℝ)^J * N + M + J * (2:ℝ)^j := by
  induction J generalizing j with
  | zero =>
    have u := bound g (2^j) 0 N
    simp only [zero_add] at u
    simpa [B] using (u.trans (le_add_of_nonneg_right pos))
  | succ J ih =>
    have v := ih (j+1) (fun i hi => by
      rw [show j+1+i=j+(i+1) by omega]
      exact test (i+1) (by omega))
    rw [pow_succ' (2:ℕ),pow_succ' (2:ℝ)] at v
    have e := local_step g (2^j) N
    have w := test 0 (by omega)
    rw [Nat.add_zero] at w
    push_cast at e ⊢
    rw [pow_succ (1/2:ℝ)]
    linarith

theorem limit (parity : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, |C g (2^j) N| < ε*N) (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |B g 1 N| < ε*N := by
  obtain ⟨J,l⟩ := exists_pow_lt_of_lt_one (show 0 < ε/3 by positivity)
      (by norm_num : (1/2:ℝ) < 1)
  have cond (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, i < k →
      |C g (2^i) N| ≤ ε/3*N := by
    induction k with
    | zero => exact Eventually.of_forall (fun _ _ h => by omega)
    | succ k ih =>
      filter_upwards [ih,parity k (ε/3) (by positivity)] with N h a
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p|rfl
      · exact h i p
      exact a.le
  obtain ⟨K,hK⟩ := exists_nat_gt ((J:ℝ)/(ε/3))
  filter_upwards [cond J,eventually_gt_atTop K] with N tests large
  have hn : (K:ℝ)<N := by exact_mod_cast large
  have last : (J:ℝ) < ε/3*N := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hK.trans hn)
  have u := truncate g N J 0 (by positivity : 0 ≤ ε/3*N)
    (fun i hi => by rw [Nat.zero_add];exact tests i hi)
  simp only [pow_zero,mul_one] at u
  linarith [mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg N)]

theorem difference (N : ℕ) :
    B g 1 N = 2*(((range N).filter fun n => g n ≤ g (n+1)).card:ℝ) - N := by
  have v (i : ℕ) : edge g 1 i = 2*(if g i ≤ g (i+1) then (1:ℝ) else 0)-1 := by
    unfold edge s
    split <;> norm_num
  unfold B
  simp_rw [v]
  rw [sum_sub_distrib,← mul_sum,sum_boole]
  simp

end TripleParity

-- The parent reduction supplies its finite-count conversion.
open OMA.R_Erdos218_erdos_218_variants_ge_R1 (ncard_eq_card_filter)
open TripleParity Filter Finset

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_ge_R1_H1_R2.H1 := by
  intro g h
  unfold Set.HasDensity
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [TripleParity.limit g h ε pos,eventually_gt_atTop 0] with N estimate np
  have den : (Set.univ ∩ Set.Iio N : Set ℕ).ncard=N := by
    have := ncard_eq_card_filter (fun _ => True) N
    simpa using this
  have ng : (0:ℝ) < N := by exact_mod_cast np
  rw [Real.dist_eq,Set.partialDensity,den,ncard_eq_card_filter,abs_lt]
  rw [difference,abs_lt] at estimate
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ ng]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ ng]
    nlinarith

