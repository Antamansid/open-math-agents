import OMAReductions.R_wp_artin_conjecture_l_functions_R1
import Mathlib

/-! A sparse grid test for Artin holomorphy.

Separate the meromorphic continuation problem from a family of finite
fourth-moment estimates. In each fixed box only a subsequence of meshes
needs to be controlled. A pole cannot escape detection even if its own
grid value is zero: rounding strictly up in both coordinates produces
a distinct sample within 2/N of the pole. -/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H3_R2

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
open Filter Topology Finset

private theorem coordinate (x : ℝ) (N R : ℕ) (hN : 0 < N) (hR : |x|+1 ≤ R) :
    ∃ i ∈ Icc (-((R:ℤ)*N)) ((R:ℤ)*N), 0 < (i:ℝ)/N - x ∧ (i:ℝ)/N - x ≤ 1/(N:ℝ) := by
  let i := ⌊x*N⌋+1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by positivity
  have hl : x*N < (i:ℝ) := by
    unfold i
    push_cast
    exact Int.lt_floor_add_one _
  have hu : (i:ℝ) ≤ x*N+1 := by
    unfold i
    push_cast
    exact add_le_add_left (Int.floor_le _) _
  have h1 : -((R:ℝ)*N) ≤ (i:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right (show -(R:ℝ) ≤ x by linarith [neg_le_abs x]) hp.le]
  have h2 : (i:ℝ) ≤ (R:ℝ)*N := by
    nlinarith [mul_le_mul_of_nonneg_right (show x+1 ≤ R by linarith [le_abs_self x]) hp.le]
  refine ⟨i,mem_Icc.mpr ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩,?_,?_⟩
  · exact sub_pos.mpr ((lt_div_iff₀ hp).mpr hl)
  · apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

private theorem sample (z : ℂ) (N R : ℕ) (hN : 0 < N) (hR : |z.re|+|z.im|+1 ≤ R) :
    let I := Icc (-((R:ℤ)*N)) ((R:ℤ)*N)
    ∃ i ∈ I, ∃ j ∈ I, let w := Complex.mk ((i:ℝ)/N) ((j:ℝ)/N)
      w ≠ z ∧ ‖w-z‖ * N ≤ 2 := by
  intro I
  obtain ⟨i,hi,hl,hu⟩ := coordinate z.re N R hN (by linarith [abs_nonneg z.im])
  obtain ⟨j,hj,hv,hw⟩ := coordinate z.im N R hN (by linarith [abs_nonneg z.re])
  refine ⟨i,hi,j,hj,?_⟩
  intro w
  constructor
  · intro e
    exact (sub_pos.mp hl).ne (congrArg Complex.re e.symm)
  · have hh := Complex.norm_le_abs_re_add_abs_im (w-z)
    simp only [w,Complex.sub_re,Complex.sub_im,abs_of_pos hl,abs_of_pos hv] at hh
    have hp : (0:ℝ) < N := by positivity
    rw [← le_div_iff₀ hp]
    exact hh.trans ((add_le_add hu hw).trans_eq (by ring))

private theorem pole (G : ℂ → ℂ) (z : ℂ) (h : MeromorphicNFAt G z)
    (bad : ¬AnalyticAt ℂ G z) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ w : ℂ, w ≠ z → ‖w-z‖ < δ → c ≤ ‖G w‖*‖w-z‖ := by
  rcases h with h | ⟨k,g,hg,hne,he⟩
  · exact (bad ((analyticAt_congr h).mpr analyticAt_const)).elim
  cases k with
  | ofNat m =>
    exfalso
    apply bad
    rw [analyticAt_congr he]
    have h₀ : AnalyticAt ℂ (fun w : ℂ => w-z) z := by fun_prop
    simpa only [Int.ofNat_eq_natCast, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
      zpow_natCast] using (h₀.pow m).mul hg
  | negSucc m =>
    let c := ‖g z‖/2
    have hc : 0 < c := by unfold c; positivity
    have near : ∀ᶠ w in 𝓝 z, c < ‖g w‖ := by
      exact hg.continuousAt.norm (lt_mem_nhds (show c < ‖g z‖ by unfold c; linarith [norm_pos_iff.mpr hne]))
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (he.and near)
    refine ⟨c,min δ 1,hc,lt_min hδ zero_lt_one,?_⟩
    intro w hw hlt
    obtain ⟨hδ',h1⟩ := lt_min_iff.mp hlt
    obtain ⟨e,ev⟩ := hd (show dist w z < δ by rwa [dist_eq_norm])
    have hn : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    change G w = (w-z)^Int.negSucc m • g w at e
    rw [e,zpow_negSucc,smul_eq_mul,norm_mul,norm_inv,norm_pow,
      inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ]
    have hpow : ‖w-z‖^m ≤ 1 := pow_le_one₀ hn.le h1.le
    calc
      _ = c*‖w-z‖^m*‖w-z‖ := by ring
      _ ≤ ‖g w‖*1*‖w-z‖ := by gcongr
      _ = _ := by ring

private theorem grid (G : ℂ → ℂ) (hm : ∀ z, MeromorphicNFAt G z)
    (test : ∀ R B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, B ≤ N ∧
      let I := Icc (-((R:ℤ)*N)) ((R:ℤ)*N)
      (∑ i ∈ I, ∑ j ∈ I, ‖G (Complex.mk ((i:ℝ)/N) ((j:ℝ)/N))‖^4) ≤ ε*(N:ℝ)^4) :
    Differentiable ℂ G := by
  intro z
  suffices AnalyticAt ℂ G z from this.differentiableAt
  by_contra bad
  obtain ⟨c,δ,hc,hδ,hp⟩ := pole G z (hm z) bad
  obtain ⟨R,hR⟩ := exists_nat_gt (|z.re|+|z.im|+1)
  obtain ⟨B,hB⟩ := exists_nat_gt (2/δ)
  obtain ⟨N,hN,hsum⟩ := test R B (c^4/32) (by positivity)
  have he : 2/δ < (N:ℝ) := hB.trans_le (by exact_mod_cast hN)
  have hn : (0:ℝ) < N := lt_trans (by positivity) he
  let I := Icc (-((R:ℤ)*N)) ((R:ℤ)*N)
  obtain ⟨i,hi,j,hj,hne,hd⟩ := sample z N R (by exact_mod_cast hn) hR.le
  let w := Complex.mk ((i:ℝ)/N) ((j:ℝ)/N)
  have hsmall : ‖w-z‖ < δ := by
    apply lt_of_mul_lt_mul_right _ hn.le
    exact hd.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp he)
  have hl : c*N ≤ ‖G w‖*2 := by
    calc
      _ ≤ ‖G w‖ * ‖w-z‖ * N := mul_le_mul_of_nonneg_right (hp w hne hsmall) hn.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  let W := fun i j : ℤ => ‖G (Complex.mk ((i:ℝ)/N) ((j:ℝ)/N))‖^4
  have pos (i j : ℤ) : 0 ≤ W i j := by unfold W; positivity
  have hu : ‖G w‖^4 ≤ c^4/32*(N:ℝ)^4 := by
    calc
      _ = W i j := rfl
      _ ≤ ∑ j ∈ I, W i j := single_le_sum (fun j _ => pos i j) hj
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, W i j :=
        single_le_sum (fun i _ => sum_nonneg (fun j _ => pos i j)) hi
      _ ≤ _ := hsum
  linarith only [hu, pow_le_pow_left₀ (by positivity) hl 4,
    show 0 < c^4*(N:ℝ)^4 by positivity]

/-- Meromorphic continuation in normal form, with no restriction on poles. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M], ∀ d : ℕ, 3 ≤ d → ∀
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ G : ℂ → ℂ, (∀ z, MeromorphicNFAt G z) ∧ ∀ s : ℂ, 1 < s.re → G s = ∏' p, f p s

/-- On each bounded square the fourth moment divided by N⁴ has liminf zero. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M], ∀ d : ℕ, 3 ≤ d → ∀
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∀ G : ℂ → ℂ, (∀ z, MeromorphicNFAt G z) →
        (∀ s : ℂ, 1 < s.re → G s = ∏' p, f p s) →
        ∀ R B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, B ≤ N ∧
          let I := Icc (-((R:ℤ)*N)) ((R:ℤ)*N)
          (∑ i ∈ I, ∑ j ∈ I, ‖G (Complex.mk ((i:ℝ)/N) ((j:ℝ)/N))‖^4) ≤ ε*(N:ℝ)^4

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1.H3 := by
  intro cont bound K M _ _ _ _ _ _ _ d hd ρ hi hir ht f hf
  obtain ⟨G,hm,hg⟩ := cont K M d hd ρ hi hir ht f hf
  exact ⟨G, grid G hm (bound K M d hd ρ hi hir ht f hf G hm hg), hg⟩

end OMA.R_wp_artin_conjecture_l_functions_R1_H3_R2
