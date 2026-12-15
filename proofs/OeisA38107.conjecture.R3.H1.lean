import OMAReductions.R_OeisA38107_conjecture_R3

import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08ee61dff7c8bdebc79adeb2a2ad4d132c85107e/proofs/OeisA38107.conjecture.R2.H1.lean#L2-L570 (via LTS Wiki)
-- Reused the certified counts. Strengthened both pre-crossing gaps and the tail cutoff.

set_option maxHeartbeats 12000000 in
section
set_option maxRecDepth 35000 in
section

/-! A telescoping tail bound and kernel certificates for Sun’s reciprocal-sum crossings. -/

namespace OMA.A38107Tail
open OeisA38107
open scoped BigOperators

private theorem square_le_power {m : ℕ} (hm : 8 ≤ m) : m^2 ≤ 2^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m+1)^2 ≤ 2*m^2 := by
      nlinarith [show 3 ≤ m by omega]
    calc
      _ ≤ 2*m^2 := hstep
      _ ≤ 2*2^(m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_succ', show m-1+1 = m+1-1 by omega]

private theorem reciprocal_bound {m : ℕ} (hm : 8 ≤ m) :
    (1 : ℝ) / a m ≤ (2*Real.log m) / ((m : ℝ)*(m-1)*Real.log 2) := by
  let n := m^2-1
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 3 ≤ m^2 := (by decide : 3 ≤ 8^2).trans (Nat.pow_le_pow_left hm _)
  have hn : 1 < n := by dsimp [n]; omega
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_eq : (n : ℝ) = (m : ℝ)^2-1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : 1 ≤ m^2)]
    norm_num
  have hlog : Real.log ((m : ℝ)^2) ≤ ((m : ℝ)-1)*Real.log 2 := by
    have hs : ((m : ℝ)^2) ≤ (2 : ℝ)^(m-1) := by exact_mod_cast square_le_power hm
    calc
      _ ≤ Real.log ((2 : ℝ)^(m-1)) := Real.log_le_log (by positivity) hs
      _ = _ := by rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  have hlogn : Real.log n ≤ 2*Real.log m := by
    calc
      _ ≤ Real.log ((m : ℝ)^2) := by
        apply Real.log_le_log (by linarith : 0 < (n : ℝ))
        rw [hn_eq]
        linarith
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogpos : 0 < Real.log n := Real.log_pos hnR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Nat.primeCounting n = a m := by
    rw [show n = m^2-1 by rfl, Nat.primeCounting_sub_one]
    exact (Nat.primesBelow_card_eq_primeCounting' _).symm
  have hcheb := (div_le_iff₀ hlogpos).mp (Chebyshev.pi_ge n)
  rw [hpi] at hcheb
  have hlogsucc : Real.log ((n : ℝ)+1) = Real.log ((m : ℝ)^2) := by
    congr 1
    rw [hn_eq]
    ring
  rw [hlogsucc, hn_eq] at hcheb
  have hprod : (m : ℝ)*(m-1)*Real.log 2 ≤ (a m : ℝ) * (2*Real.log m) := by
    calc
      _ ≤ ((m : ℝ)^2-1)*Real.log 2-Real.log ((m : ℝ)^2) := by
        linarith only [hlog]
      _ ≤ (a m : ℝ)*Real.log n := by simpa only [hn_eq] using hcheb
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
  have hden : 0 < (m : ℝ)*(m-1)*Real.log 2 :=
    mul_pos (mul_pos (by linarith) (by linarith)) hlog2
  have ha : 0 < (a m : ℝ) := by
    have hs : 0 < (a m : ℝ)*(2*Real.log m) := hden.trans_le hprod
    exact pos_of_mul_pos_left hs (by positivity)
  exact (div_le_div_iff₀ ha hden).mpr (by simpa only [one_mul, mul_comm] using hprod)

private noncomputable def majorant (m : ℕ) : ℝ :=
  (2 / Real.log 2) * ((Real.log m + 1) / ((m : ℝ) - 1))

private theorem reciprocal_le_difference {m : ℕ} (hm : 8 ≤ m) :
    1 / (a m : ℝ) ≤ majorant m - majorant (m+1) := by
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := by positivity
  have hδ : 0 < (m : ℝ)-1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log ((m : ℝ)+1) - Real.log m ≤ 1/(m : ℝ) := by
    rw [← Real.log_div (by positivity) hmp.ne']
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ)+1)/m by positivity)
    rw [show ((m : ℝ)+1)/m-1 = 1/m by field_simp; ring] at hh
    exact hh
  have hterm : ((m : ℝ)-1)*(Real.log ((m : ℝ)+1)-Real.log m) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hlogm hδ.le).trans ?_
    rw [mul_one_div]
    exact (div_le_one hmp).mpr (by linarith)
  refine (reciprocal_bound hm).trans ?_
  unfold majorant
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  nlinarith only [hterm]

private theorem telescope (M K : ℕ) (hle : M ≤ K) :
    (∑ i ∈ Finset.Icc M K, (majorant i - majorant (i+1))) =
      majorant M - majorant (K+1) := by
  induction K, hle using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← Finset.Ico_succ_right_eq_Icc] at ih ⊢
    change (∑ i ∈ Finset.Ico M (K+1), _) = _ at ih
    change (∑ i ∈ Finset.Ico M (K+1+1), _) = _
    rw [Finset.sum_Ico_succ_top (by omega : M ≤ K+1), ih]
    ring

private theorem tail_le {M K : ℕ} (hm : 8 ≤ M) :
    (∑ i ∈ Finset.Icc M K, (1 : ℝ)/a i) ≤ majorant M := by
  have majorant_nonneg (x : ℕ) (hx : 8 ≤ x) : 0 ≤ majorant x := by
    unfold majorant
    have hxR : (8 : ℝ) ≤ x := by exact_mod_cast hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hden : 0 ≤ (x : ℝ)-1 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  by_cases hMK : M ≤ K
  · calc
      _ ≤ ∑ i ∈ Finset.Icc M K, (majorant i - majorant (i+1)) :=
        Finset.sum_le_sum fun i hi ↦ reciprocal_le_difference (hm.trans (Finset.mem_Icc.mp hi).1)
      _ = majorant M - majorant (K+1) := telescope M K hMK
      _ ≤ _ := sub_le_self _ (majorant_nonneg _ (by omega))
  · rw [Finset.Icc_eq_empty hMK, Finset.sum_empty]
    exact majorant_nonneg _ hm

/-- Uniform bound for the part of any reciprocal block beginning at 256. -/
theorem tail_256 (K : ℕ) : (∑ i ∈ Finset.Icc 256 K, (1 : ℝ)/a i) ≤ 20/255 := by
  refine (tail_le (by decide : 8 ≤ 256)).trans ?_
  unfold majorant
  norm_num only [Nat.cast_ofNat]
  rw [show Real.log (256 : ℝ) = 8*Real.log 2 by
    rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]; norm_num]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  field_simp
  linarith

/-- Uniform bound at the cutoff in the merged reduction. -/
theorem tail_131072 (K : ℕ) :
    (∑ i ∈ Finset.Icc 131072 K, (1 : ℝ)/a i) < 1/3000 := by
  refine (tail_le (by decide : 8 ≤ 131072)).trans_lt ?_
  unfold majorant
  norm_num only [Nat.cast_ofNat]
  rw [show Real.log (131072 : ℝ) = 17*Real.log 2 by
    rw [show (131072 : ℝ) = 2^17 by norm_num, Real.log_pow]; norm_num]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  field_simp
  linarith

end OMA.A38107Tail


namespace OMA.A38107Counts
open OeisA38107
open scoped BigOperators

private def wheel : ℕ := 3350850684932979117652665123754814942022584063591740702576779884286208799035732771005626138126763314259280802118502282445926550135522251856727692533193070412811083330325659322041700029792166250734253390513754466045711240338462701034020262992581378423147276636643647155396305352541105541439434840109915068285430675068591638581980604162940383356586739198268782104924614076605793562865241982176207428620969776803149467431386807972438247689158656000000000000000000000000000000000000000000000000000000000000000

private theorem wheel_valid : wheel = Nat.factorial 255 := by decide +kernel

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 255 then decide (Nat.Prime n) else n.gcd wheel == 1

private theorem testPrime_correct {n : ℕ} (hn : n < 65536) :
    testPrime n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ 255
  · simp [testPrime, hsmall]
  · simp only [testPrime, if_neg hsmall, beq_iff_eq, wheel_valid]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hms hdiv ↦ ?_⟩
      have hroot : Nat.sqrt n < 256 := Nat.sqrt_lt'.mpr hn
      have hmfact : m ∣ Nat.factorial 255 := Nat.dvd_factorial (by omega) (by omega)
      have hg := Nat.dvd_gcd hdiv hmfact
      rw [h, Nat.dvd_one] at hg
      omega
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd ↦ hsmall (hp.dvd_factorial.mp hd))

private def blockCount (i : ℕ) : ℕ :=
  ((List.range (2*i+1)).filter (fun t ↦ testPrime (i^2+t))).length

private theorem square_succ (i : ℕ) : (i+1)^2 = i^2+(2*i+1) := by ring

private theorem blockCount_correct {i : ℕ} (hi : i < 255) :
    blockCount i = ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime).card := by
  have hd : ((List.range (2*i+1)).filter (fun t ↦ testPrime (i^2+t))).Nodup :=
    (List.nodup_range).filter _
  unfold blockCount
  rw [← List.toFinset_card_of_nodup hd, List.toFinset_filter, List.toFinset_range]
  apply Finset.card_bij (fun t _ ↦ i^2+t)
  · intro t ht
    obtain ⟨ht, htest⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp ht
    have hupper : (i+1)^2 ≤ 65536 := by
      exact (Nat.pow_le_pow_left (by omega : i+1 ≤ 256) 2).trans (by decide)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩,
      testPrime_correct (by rw [square_succ] at hupper; omega) |>.mp htest⟩
    rw [square_succ]
    omega
  · intro t _ u _ h
    omega
  · intro t ht
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
    have hupper : (i+1)^2 ≤ 65536 :=
      (Nat.pow_le_pow_left (by omega : i+1 ≤ 256) 2).trans (by decide)
    rw [square_succ] at hu
    have hrestore : i^2+(t-i^2) = t := by omega
    refine ⟨t-i^2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hrestore⟩
    rw [hrestore]
    exact (testPrime_correct (by rw [square_succ] at hupper; omega)).mpr hp

private theorem count_succ (i : ℕ) (hi : i < 255) : a (i+1) = a i + blockCount i := by
  classical
  rw [blockCount_correct hi]
  have hmono : i^2 ≤ (i+1)^2 := Nat.pow_le_pow_left (by omega) _
  have he :
      Nat.primesBelow ((i+1)^2) =
        Nat.primesBelow (i^2) ∪ ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime) := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hp,hpprime⟩
      by_cases h : p < i^2
      · exact Or.inl ⟨h,hpprime⟩
      · exact Or.inr ⟨⟨by omega,hp⟩,hpprime⟩
    · rintro (⟨hp,hpprime⟩ | ⟨⟨_,hp⟩,hpprime⟩)
      · exact ⟨hp.trans_le hmono,hpprime⟩
      · exact ⟨hp,hpprime⟩
  have hd : Disjoint (Nat.primesBelow (i^2)) ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_le_of_gt (Nat.mem_primesBelow.mp hp).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
  unfold a
  rw [he, Finset.card_union_of_disjoint hd]

/-- Cumulative prime counts at the squares used by the finite inequalities. -/
def counts : Array ℕ := #[
  0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30,
  34, 39, 44, 48, 54, 61, 66, 72, 78, 85, 92, 99,
  105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200,
  210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329,
  342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487,
  503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675,
  690, 705, 722, 739, 757, 779, 793, 811, 834, 847, 867, 886,
  906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121,
  1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381,
  1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667,
  1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976,
  2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310,
  2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672,
  2702, 2729, 2757, 2788, 2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043,
  3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436,
  3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868,
  3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313,
  4352, 4396, 4436, 4480, 4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781,
  4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106, 5152, 5191, 5229, 5274,
  5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
  5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320,
  6365, 6414, 6454, 6495]

private theorem counts_check_0 : ∀ i : Fin 32,
    counts[0+i.val]! + blockCount (0+i.val) = counts[0+i.val+1]! := by decide +kernel

private theorem counts_check_32 : ∀ i : Fin 32,
    counts[32+i.val]! + blockCount (32+i.val) = counts[32+i.val+1]! := by decide +kernel

private theorem counts_check_64 : ∀ i : Fin 32,
    counts[64+i.val]! + blockCount (64+i.val) = counts[64+i.val+1]! := by decide +kernel

private theorem counts_check_96 : ∀ i : Fin 32,
    counts[96+i.val]! + blockCount (96+i.val) = counts[96+i.val+1]! := by decide +kernel

private theorem counts_check_128 : ∀ i : Fin 32,
    counts[128+i.val]! + blockCount (128+i.val) = counts[128+i.val+1]! := by decide +kernel

private theorem counts_check_160 : ∀ i : Fin 32,
    counts[160+i.val]! + blockCount (160+i.val) = counts[160+i.val+1]! := by decide +kernel

private theorem counts_check_192 : ∀ i : Fin 32,
    counts[192+i.val]! + blockCount (192+i.val) = counts[192+i.val+1]! := by decide +kernel

private theorem counts_check_224 : ∀ i : Fin 31,
    counts[224+i.val]! + blockCount (224+i.val) = counts[224+i.val+1]! := by decide +kernel

private theorem counts_check (i : ℕ) (hi : i < 255) :
    counts[i]! + blockCount i = counts[i+1]! := by
  by_cases h0 : i < 32
  · have H := counts_check_0 ⟨i-0, by omega⟩
    simpa only [show 0+(i-0)=i by omega] using H
  by_cases h32 : i < 64
  · have H := counts_check_32 ⟨i-32, by omega⟩
    simpa only [show 32+(i-32)=i by omega] using H
  by_cases h64 : i < 96
  · have H := counts_check_64 ⟨i-64, by omega⟩
    simpa only [show 64+(i-64)=i by omega] using H
  by_cases h96 : i < 128
  · have H := counts_check_96 ⟨i-96, by omega⟩
    simpa only [show 96+(i-96)=i by omega] using H
  by_cases h128 : i < 160
  · have H := counts_check_128 ⟨i-128, by omega⟩
    simpa only [show 128+(i-128)=i by omega] using H
  by_cases h160 : i < 192
  · have H := counts_check_160 ⟨i-160, by omega⟩
    simpa only [show 160+(i-160)=i by omega] using H
  by_cases h192 : i < 224
  · have H := counts_check_192 ⟨i-192, by omega⟩
    simpa only [show 192+(i-192)=i by omega] using H
  have H := counts_check_224 ⟨i-224, by omega⟩
  simpa only [show 224+(i-224)=i by omega] using H

/-- The array values agree with the pinned definition. -/
theorem count_at {i : ℕ} (hi : i ≤ 255) : a i = counts[i]! := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [count_succ i (by omega), ih (by omega)]
    exact counts_check i (by omega)

end OMA.A38107Counts



namespace OMA.A38107Tail

open OeisA38107
open scoped BigOperators

private def certifiedSum (j k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc j k, (1 : ℚ) / (OMA.A38107Counts.counts[i]! : ℚ)

private theorem certifiedSum_correct {j k : ℕ} (hk : k ≤ 255) :
    (∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) = (certifiedSum j k : ℝ) := by
  unfold certifiedSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [OMA.A38107Counts.count_at ((Finset.mem_Icc.mp hi).2.trans hk)]

private theorem prefix_255 :
    (∑ i ∈ Finset.Icc 5 255, (1 : ℝ)/a i) < 92/100 := by
  rw [certifiedSum_correct (by decide : 255 ≤ 255)]
  calc
    _ < ((92/100 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (show certifiedSum 5 255 < 92/100 from by decide +kernel)
    _ = _ := by norm_num

private theorem total_tail_5 (K : ℕ) : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ)/a i) < 1 := by
  have hsub : Finset.Icc 5 K ⊆ Finset.Icc 5 255 ∪ Finset.Icc 256 K := by
    intro i hi
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    by_cases h : i ≤ 255
    · exact Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨hl,h⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_Icc.mpr ⟨by omega,hr⟩))
  have hd : Disjoint (Finset.Icc 5 255) (Finset.Icc 256 K) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h₁ := (Finset.mem_Icc.mp hi).2
    have h₂ := (Finset.mem_Icc.mp hj).1
    omega
  calc
    _ ≤ ∑ i ∈ Finset.Icc 5 255 ∪ Finset.Icc 256 K, (1 : ℝ)/a i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ by positivity)
    _ = _ := Finset.sum_union hd
    _ < 92/100 + 20/255 := add_lt_add_of_lt_of_le prefix_255 (tail_256 K)
    _ < 1 := by norm_num

private theorem crossing_3_before : (∑ i ∈ Finset.Icc 3 17, (1 : ℝ)/a i) ≤ 1 - 1/3000 := by
  rw [certifiedSum_correct (by decide : 17 ≤ 255)]
  calc
    _ ≤ ((1-1/3000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (show certifiedSum 3 17 ≤ 1-1/3000 from by decide +kernel)
    _ = _ := by norm_num

private theorem crossing_3_after : 1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 3 18, (1 : ℝ)/a i) := by
  rw [certifiedSum_correct (by decide : 18 ≤ 255)]
  calc
    _ = ((1 + 1/3000 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr
      (show 1 + 1/3000 ≤ certifiedSum 3 18 from by decide +kernel)

private theorem crossing_4_before : (∑ i ∈ Finset.Icc 4 73, (1 : ℝ)/a i) ≤ 1 - 1/3000 := by
  rw [certifiedSum_correct (by decide : 73 ≤ 255)]
  calc
    _ ≤ ((1-1/3000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (show certifiedSum 4 73 ≤ 1-1/3000 from by decide +kernel)
    _ = _ := by norm_num

private theorem crossing_4_after : 1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 4 74, (1 : ℝ)/a i) := by
  rw [certifiedSum_correct (by decide : 74 ≤ 255)]
  calc
    _ = ((1 + 1/3000 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr
      (show 1 + 1/3000 ≤ certifiedSum 4 74 from by decide +kernel)

end OMA.A38107Tail


end
end
namespace LiftCount
open OeisA38107 OMA.A38107Tail Finset
noncomputable def S (j k : ℕ) : ℝ := ∑ i ∈ Icc j k, (1:ℝ)/a i
noncomputable def P (u : ℕ) : ℝ := ∑ i ∈ range u, (1:ℝ)/a i

theorem sub {j k : ℕ} (h : j ≤ k+1) : S j k = P (k+1) - P j := by
  unfold P S
  rw [← sum_Ico_eq_sub _ h]
  congr 1

theorem sn (j : ℕ) : Monotone (S j) := by
  intro k v h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun i _ _ => by positivity)

theorem pn : Monotone P := by
  intro k v h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)

theorem pos (i : ℕ) (hi : 2 ≤ i) : 0 < (1:ℝ)/a i := by
  have H : a 2 ≤ a i :=
    card_le_card (Nat.primesBelow_mono (Nat.pow_le_pow_left hi _))
  rw [a_2] at H
  exact one_div_pos.mpr (by exact_mod_cast (show 0 < a i by omega))

theorem less (k : ℕ) : S 2 k < 2 := by
  by_cases h : k ≤ 4
  · have E : S 2 4 = 11/12 := by
      unfold S
      rw [show Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
      norm_num [a_2,a_3,a_4]
    linarith [sn 2 h]
  have E : S 2 4 = 11/12 := by
    unfold S
    rw [show Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
    norm_num [a_2,a_3,a_4]
  have H : S 5 k < 1 := total_tail_5 k
  rw [sub (by decide : 2 ≤ 4+1)] at E
  rw [sub (by omega : 5 ≤ k+1)] at H
  rw [sub (by omega)]
  norm_num at E
  linarith

theorem gap (j k : ℕ) (lo : 2 ≤ j) (hi : j ≤ 4) :
    S j k ≤ 1 - 1/3000 ∨ 1 + 1/3000 ≤ S j k := by
  have aux {l r : ℕ} (A : S l r ≤ 1 - 1/3000) (B : 1 + 1/3000 ≤ S l (r+1)) :
      S l k ≤ 1 - 1/3000 ∨ 1 + 1/3000 ≤ S l k := by
    rcases le_or_gt k r with e|e
    · exact Or.inl ((sn l e).trans A)
    exact Or.inr (B.trans (sn l e))
  interval_cases j
  · apply aux (r:=4)
    · unfold S
      rw [show Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
      norm_num [a_2,a_3,a_4]
    · unfold S
      rw [show Icc 2 (4+1) = ({2,3,4,5} : Finset ℕ) by decide]
      norm_num [a_2,a_3,a_4,a_5]
  · exact aux crossing_3_before crossing_3_after
  · exact aux crossing_4_before crossing_4_after
theorem start_le {j i : ℕ} (h : i ≤ j) (k : ℕ) : S j k ≤ S i k :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc h le_rfl) (fun _ _ _ => by positivity)

theorem tailP (k : ℕ) (hk : 131072 ≤ k) :
    P (k+1) < P 131072 + 1/3000 := by
  have H : S 131072 k < 1/3000 := tail_131072 k
  rw [sub (by omega)] at H
  linarith

theorem locate : ∀ j k u v : ℕ, 2 ≤ j → j ≤ k → 2 ≤ u → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) < 2 ∧
    ((∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) = 1 + (∑ i ∈ Finset.Icc u v, (1:ℝ)/a i) →
      j ≤ 4 ∧ u < 131072 ∧ min k v < 131072) := by
  intro j k u v hj hk hu hv
  refine ⟨(start_le hj k).trans_lt (less k),?_⟩
  intro e
  change S j k = 1 + S u v at e
  have H : 0 < S u v := sum_pos' (fun _ _ => by positivity)
    ⟨u,mem_Icc.mpr ⟨le_rfl,hv⟩,pos u hu⟩
  have hj' : j ≤ 4 := by
    by_contra! h
    have le : S 5 k < 1 := total_tail_5 k
    linarith [start_le (by omega : 5 ≤ j) k]
  have hu' : u < 131072 := by
    by_contra! h
    have le : S 131072 v < 1/3000 := tail_131072 v
    rcases gap j k hj hj' with a|a <;> linarith [start_le h v]
  refine ⟨hj',hu',?_⟩
  by_contra! big
  have ka : 131072 ≤ k := by omega
  have va : 131072 ≤ v := by omega
  rw [sub (by omega : j ≤ k+1),sub (by omega : u ≤ v+1)] at e
  have KL := pn (by omega : 131072 ≤ k+1)
  have VL := pn (by omega : 131072 ≤ v+1)
  have KU := tailP k ka
  have VU := tailP v va
  have ju : j ≤ u := by
    by_contra! h
    linarith [pn h.le]
  have G := gap j (u-1) hj hj'
  rw [sub (by omega),Nat.sub_add_cancel (by omega : 1 ≤ u)] at G
  rcases G with g|g <;> linarith
def hits : Set (ℕ × ℕ × ℕ × ℕ) := {w | 2 ≤ w.1 ∧ w.1 ≤ w.2.1 ∧
  2 ≤ w.2.2.1 ∧ w.2.2.1 ≤ w.2.2.2 ∧ S w.1 w.2.1 = 1 + S w.2.2.1 w.2.2.2}

def encode (w : ℕ × ℕ × ℕ × ℕ) := (w.1,w.2.2.1,min w.2.1 w.2.2.2)

theorem grows {l r s : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) (hs : r < s) :
    S l r < S l s := by
  apply sum_lt_sum_of_subset (Icc_subset_Icc_right hs.le)
    (mem_Icc.mpr ⟨hr.trans hs.le,le_rfl⟩ : s ∈ Icc l s) (by simp [hs.not_ge])
  · exact pos _ (by omega)
  · exact fun _ _ _ => by positivity

theorem inject : Set.InjOn encode hits := by
  rintro ⟨j,k,u,v⟩ ⟨hj,hk,hu,hv,e⟩ ⟨i,r,t,s⟩ ⟨hi,hr,ht,hs,f⟩ eq
  simp only [encode,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,E⟩ := eq
  change S j k = 1 + S u v at e
  change S j r = 1 + S u s at f
  simp only at hj hk hu hv hi hr ht hs
  have K : k=r := by
    rcases lt_trichotomy k r with h|h|h
    · have a := grows hj hk h
      have b := sn u (by omega : s ≤ v)
      linarith
    · exact h
    · have a := grows hj hr h
      have b := sn u (by omega : v ≤ s)
      linarith
  subst r
  have V : v=s := by
    rcases lt_trichotomy v s with h|h|h
    · linarith [grows hu hv h]
    · exact h
    · linarith [grows hu hs h]
  rw [V]

theorem bounded (M : ℕ) (hm : 131072 ≤ M) : hits.Finite ∧ hits.ncard ≤ 3 * M^2 := by
  let box : Finset (ℕ × ℕ × ℕ) := (Icc 2 4) ×ˢ (range M ×ˢ range M)
  have incl : encode '' hits ⊆ (box : Set (ℕ × ℕ × ℕ)) := by
    rintro _ ⟨⟨j,k,u,v⟩,⟨hj,hk,hu,hv,e⟩,rfl⟩
    obtain ⟨j4,ub,eb⟩ := (locate j k u v hj hk hu hv).2 e
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hj,j4⟩,mem_product.mpr
      ⟨mem_range.mpr (ub.trans_le hm),mem_range.mpr (eb.trans_le hm)⟩⟩
  have fin := box.finite_toSet.subset incl
  refine ⟨fin.of_finite_image inject,?_⟩
  rw [← inject.ncard_image]
  refine (Set.ncard_le_ncard incl box.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  simp only [box,card_product,card_range,Nat.card_Icc]
  norm_num [pow_two,mul_assoc]

theorem finite_count : hits.Finite ∧ hits.ncard ≤ 3 * 131072^2 :=
  bounded 131072 le_rfl
end LiftCount

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R3.H1 := LiftCount.locate
