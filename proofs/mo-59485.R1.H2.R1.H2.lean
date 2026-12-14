import OMAReductions.R_mo_59485_R1_H2_R1
import Mathlib
open Real Int Filter
namespace LangOrbit
noncomputable def T (x : ℝ) : ℝ := (Int.fract x)⁻¹
noncomputable def Q (x : ℝ) (r : ℚ) : ℝ := 1/((r.den:ℝ)^2*|x-r|)


def good (x ε : ℝ) (r : ℚ) : Prop :=
  2 ≤ r.den ∧ |x-r| < 1 / ((r.den:ℝ)^2 * Real.log r.den ^ (1+ε))

lemma short_list (x ε : ℝ) (he : 0 < ε) :
    {r : ℚ | good x ε r ∧ r.den < 8}.Finite := by
  let c := 1/(Real.log 2 ^ (1+ε))
  let B := (|x|+c)*8
  let A := Set.Icc (⌊-B⌋ : ℤ) ⌈B⌉
  refine (((Set.finite_Icc (⌊-B⌋ : ℤ) ⌈B⌉).prod (Set.finite_Icc (2:ℕ) 7)).image
    (fun z : ℤ × ℕ => (z.1:ℚ)/z.2)).subset ?_
  rintro r ⟨⟨hden,herr⟩,hl⟩
  have hd : (2:ℝ) ≤ r.den := by exact_mod_cast hden
  have hd' : (r.den:ℝ) ≤ 8 := by exact_mod_cast hl.le
  have hd0 : 0 < (r.den:ℝ) := by linarith
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc : 0 < c := by unfold c; positivity
  have hr : |x-r| < c := by
    refine herr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    apply le_trans (Real.rpow_le_rpow hp.le (Real.log_le_log (by norm_num) hd)
      (by linarith : 0 ≤ 1+ε))
    have hlog : 0 ≤ Real.log r.den := Real.log_nonneg (by linarith)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  have hr' : |(r:ℝ)| ≤ |x|+c := by
    rw [abs_sub_comm] at hr
    have h := abs_add_le ((r:ℝ)-x) x
    rw [sub_add_cancel] at h
    linarith
  have hn : |(r.num:ℝ)| ≤ B := by
    rw [Rat.cast_def,abs_div,abs_of_pos hd0,div_le_iff₀ hd0] at hr'
    exact hr'.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  obtain ⟨h1,h2⟩ := abs_le.mp hn
  refine ⟨(r.num,r.den),⟨⟨?_,?_⟩,hden,by omega⟩,Rat.num_div_den _⟩
  · exact_mod_cast (Int.floor_le (-B)).trans h1
  · exact_mod_cast h2.trans (Int.le_ceil B)

lemma legendre (x ε : ℝ) (he : 0 < ε) (r : ℚ) (hr : good x ε r) (hd : 8 ≤ r.den) :
    ∃ n, r = x.convergent n := by
  apply Real.exists_rat_eq_convergent
  have hl := Real.log_le_log (show (0:ℝ) < 2^3 by positivity)
    (show (2:ℝ)^3 ≤ r.den by exact_mod_cast hd)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hp : 2 ≤ Real.log r.den := by linarith [Real.log_two_gt_d9]
  have hpow : 2 ≤ Real.log r.den ^ (1+ε) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log r.den)
      (by linarith : 1 ≤ 1+ε)
    rw [Real.rpow_one] at this
    exact hp.trans this
  have hd0 : 0 < r.den := Rat.den_pos _
  refine hr.2.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

lemma compare (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℝ, (n:ℝ) ≤ 4*L+1 →
    (n:ℝ)^(1+ε/2)+n ≤ L^(1+ε) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(8:ℝ)^(1+ε))),
    eventually_ge_atTop 2] with n hn hn' L hL
  have hi : 2 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0 ≤ L := by linarith
  have h1 := Real.rpow_le_rpow hn0.le (show (n:ℝ) ≤ 8*L by linarith)
    (show 0 ≤ 1+ε by linarith)
  rw [Real.mul_rpow (by norm_num) hl] at h1
  have h2 : (n:ℝ)^(1+ε) = (n:ℝ)^(1+ε/2)*(n:ℝ)^(ε/2) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have h3 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ))
    (show 1 ≤ 1+ε/2 by linarith)
  rw [Real.rpow_one] at h3
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8^(1+ε) by positivity)
  have h4 := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ (n:ℝ)^(1+ε/2) by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 8^(1+ε) by positivity)]

theorem sufficient (x : ℝ) (hx : Irrational x)
    (bounds : ∀ n : ℕ, (n:ℝ) ≤ 4*Real.log (x.convergent n).den+1 ∧
      |Q x (x.convergent n)-T^[n + 1] x| ≤ (n:ℝ))
    (growth : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, T^[n + 1] x ≤ (n:ℝ)^(1+δ))
    (ε : ℝ) (he : 0 < ε) : {r : ℚ | good x ε r}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((growth (ε/2) (by linarith)).and (compare ε he))
  refine ((short_list x ε he).union (((Finset.range N).finite_toSet).image x.convergent)).subset ?_
  intro r hr
  change good x ε r at hr
  by_cases hd : r.den < 8
  · exact Or.inl ⟨hr,hd⟩
  obtain ⟨n,rfl⟩ := legendre x ε he r hr (le_of_not_gt hd)
  refine Or.inr ⟨n,Finset.mem_range.mpr ?_,rfl⟩
  by_contra! h
  obtain ⟨hg,hc⟩ := hN n h
  obtain ⟨hi,hq⟩ := bounds n
  let r := x.convergent n
  have hd0 : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hl : 0 < Real.log r.den := Real.log_pos (by exact_mod_cast (show 1 < r.den from hr.1))
  have ha := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat r))
  have hu : Real.log r.den ^ (1+ε) < Q x r := by
    have hh := hr.2
    change |x-(r:ℝ)| < 1 / ((r.den:ℝ)^2*Real.log r.den ^ (1+ε)) at hh
    rw [lt_div_iff₀ (by positivity)] at hh
    unfold Q
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hz := hc _ hi
  exact hu.not_ge ((show Q x r ≤ (n:ℝ)^(1+ε/2)+n by
    have := (abs_le.mp hq).2
    dsimp only [r]
    linarith).trans hz)

end LangOrbit

theorem OMA.solution : OMA.R_mo_59485_R1_H2_R1.H2 := LangOrbit.sufficient
