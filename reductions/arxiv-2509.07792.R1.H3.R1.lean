import OMAReductions.R_arxiv_2509_07792_R1
import Mathlib

/-! Removing a linear taper of width √T from the discrete mixed moment.

A count of zeros with multiplicity of at most T^(2/3) in the transition
interval and a pointwise derivative estimate of size T^(1/(3k)) give a
total error at most T. This is negligible even with just one power of log.
The main analytic target is the linearly tapered moment, with no derivative
or simplicity assumptions on the zeros beyond the stated RH inputs. -/

namespace OMA.R_arxiv_2509_07792_R1_H3_R1

open Filter Topology Finset OMA.S_arxiv_2509_07792

private theorem scale (E : ℝ → ℂ) (d : ℕ) (hd : d ≠ 0)
    (he : ∀ᶠ T : ℝ in atTop, ‖E T‖ ≤ T) :
    Tendsto (fun T : ℝ => E T / ((T / (2 * Real.pi) *
      Real.log (T / (2 * Real.pi)) ^ d : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hl : Tendsto (fun T : ℝ => Real.log (T / (2*Real.pi)) ^ d) atTop atTop :=
    (tendsto_pow_atTop hd).comp (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hp))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hl.const_div_atTop (2*Real.pi))
  filter_upwards [he, eventually_gt_atTop (0:ℝ), hl.eventually (eventually_gt_atTop (0:ℝ))]
    with T hT ht hL
  let L := Real.log (T / (2 * Real.pi)) ^ d
  change 0 < L at hL
  change ‖E T / ((T / (2*Real.pi) * L : ℝ) : ℂ)‖ ≤ 2*Real.pi/L
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ T / (T / (2*Real.pi) * L) := by gcongr
    _ = _ := by field_simp

private theorem remove (S U : Set ℝ) (hs : S.Finite) (hu : U.Finite) (sub : S ⊆ U)
    (m : ℝ → ℕ) (g : ℝ → ℂ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, w x = 1) (hw' : ∀ x ∈ U, |w x| ≤ 1) (B : ℝ)
    (hg : ∀ x ∈ U \ S, ‖g x‖ ≤ B) :
    ‖(∑ᶠ x ∈ U, (w x : ℂ) * ((m x : ℂ) * g x)) - (∑ᶠ x ∈ S, (m x : ℂ)*g x)‖ ≤
      (∑ᶠ x ∈ U \ S, (m x:ℝ)) * B := by
  classical
  let f := fun x => (w x : ℂ) * ((m x : ℂ) * g x)
  have he : (∑ x ∈ hs.toFinset, (m x:ℂ)*g x) = ∑ x ∈ hs.toFinset, f x := by
    refine sum_congr rfl fun x hx => ?_
    simp only [f,hw _ (hs.mem_toFinset.mp hx),Complex.ofReal_one,one_mul]
  have hdiff : (U \ S).Finite := hu.sdiff
  have sd : hdiff.toFinset = hu.toFinset \ hs.toFinset := by ext; simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hu, finsum_mem_eq_finite_toFinset_sum _ hs, he,
    ← sum_sdiff_eq_sub (f:=f) (Set.Finite.toFinset_subset_toFinset.mpr sub),
    finsum_mem_eq_finite_toFinset_sum _ hdiff,← sd,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun x hx => ?_
  have h := hdiff.mem_toFinset.mp hx
  unfold f
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((m x:ℝ) * ‖g x‖) := by gcongr; exact hw' x h.1
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hg x h) (by positivity)

private theorem power {k : ℕ} (hk : 2 ≤ k) (T : ℝ) (ht : 0 < T)
    (v : Fin k → ℂ) (hv : ∀ j, ‖v j‖ ≤ T ^ (1 / (3*(k:ℝ)))) :
    ‖∏ j, v j‖ ≤ T ^ ((1:ℝ)/3) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin k, T ^ (1 / (3*(k:ℝ))) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hv j)
    _ = _ := by
      have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [prod_const,card_univ,Fintype.card_fin,← Real.rpow_mul_natCast ht.le]
      congr 1
      field_simp

/-- A linearly tapered mixed moment with the prescribed leading constant. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ k : ℕ, 2 ≤ k → ∀ n : Fin k → ℕ, (∀ j, 1 ≤ n j) →
    Tendsto (fun T : ℝ =>
      (∑ᶠ γ ∈ zeroOrdinates (T + Real.sqrt T),
        ((min 1 ((T + Real.sqrt T - γ) / Real.sqrt T) : ℝ) : ℂ) *
        ((zeroMultiplicity γ : ℂ) * ∏ j, iteratedDeriv (n j) riemannZeta (1/2+γ*Complex.I))) /
      ((T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) ^ (∑ j, n j + 1) : ℝ) : ℂ))
        atTop (𝓝 (leadingConstant n : ℂ))

/-- A short-interval zero count, including multiplicities. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ᶠ T : ℝ in atTop,
    (∑ᶠ γ ∈ zeroOrdinates (T + Real.sqrt T) \ zeroOrdinates T,
      (zeroMultiplicity γ : ℝ)) ≤ T ^ ((2:ℝ)/3)

/-- A subpower estimate on a single derivative in the transition interval. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ d : ℕ, 1 ≤ d → ∀ η : ℝ, 0 < η →
    ∀ᶠ T : ℝ in atTop, ∀ γ ∈ zeroOrdinates (T + Real.sqrt T) \ zeroOrdinates T,
      ‖iteratedDeriv d riemannZeta (1/2+γ*Complex.I)‖ ≤ T^η

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_07792_R1.H3 := by
  intro smooth count small rh k hk n hn
  let W := fun T γ : ℝ => min 1 ((T+Real.sqrt T-γ)/Real.sqrt T)
  let g := fun γ : ℝ => ∏ j, iteratedDeriv (n j) riemannZeta (1/2+γ*Complex.I)
  let A := fun T : ℝ => ∑ᶠ γ ∈ zeroOrdinates (T + Real.sqrt T),
    (W T γ : ℂ)*((zeroMultiplicity γ:ℂ)*g γ)
  have fin (T : ℝ) : (zeroOrdinates T).Finite :=
    (OMA.R_arxiv_2509_07792_R1.bijOn_zeroOrdinates rh T).finite_iff_finite.mpr
      (OMA.R_arxiv_2509_07792_R1.zeroSet_finite T)
  have all : ∀ᶠ T : ℝ in atTop, ∀ j : Fin k,
      ∀ γ ∈ zeroOrdinates (T + Real.sqrt T) \ zeroOrdinates T,
      ‖iteratedDeriv (n j) riemannZeta (1/2+γ*Complex.I)‖ ≤ T^(1/(3*(k:ℝ))) := by
    apply eventually_all.mpr
    intro j
    exact small rh _ (hn j) _ (by have : 0 < k := by omega
                                  positivity)
  have error : ∀ᶠ T : ℝ in atTop, ‖A T - mixedMoment n T‖ ≤ T := by
    filter_upwards [all, count rh, eventually_gt_atTop (0:ℝ)] with T ha hc ht
    have hr := Real.sqrt_pos.mpr ht
    have sub : zeroOrdinates T ⊆ zeroOrdinates (T + Real.sqrt T) :=
      fun x hx => ⟨hx.1,by linarith [hx.2.1],hx.2.2⟩
    have hw (x : ℝ) (hx : x ∈ zeroOrdinates T) : W T x = 1 :=
      min_eq_left ((le_div_iff₀ hr).mpr (by linarith [hx.2.1]))
    have hw' (x : ℝ) (hx : x ∈ zeroOrdinates (T+Real.sqrt T)) : |W T x| ≤ 1 := by
      have h : 0 ≤ W T x := le_min zero_le_one
        (div_nonneg (sub_nonneg.mpr hx.2.1) hr.le)
      rw [abs_of_nonneg h]
      exact min_le_left _ _
    apply (remove _ _ (fin T) (fin _) sub zeroMultiplicity g (W T) hw hw' (T^((1:ℝ)/3))
      (fun x hx => power hk T ht _ (fun j => ha j x hx))).trans
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ T^((1:ℝ)/3))).trans
    rw [← Real.rpow_add ht,show (2:ℝ)/3+1/3=1 by norm_num,Real.rpow_one]
  have lim := scale (fun T => A T - mixedMoment n T) (∑ j, n j + 1) (by omega) error
  have res := (smooth rh k hk n hn).sub lim
  rw [sub_zero] at res
  apply res.congr'
  exact Eventually.of_forall fun T => by
    change A T / _ - (A T - mixedMoment n T) / _ = mixedMoment n T / _
    rw [sub_div, sub_sub_cancel]

end OMA.R_arxiv_2509_07792_R1_H3_R1
