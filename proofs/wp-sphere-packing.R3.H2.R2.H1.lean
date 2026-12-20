import OMAReductions.R_wp_sphere_packing_R3_H2_R2
/-! Multiplicative Brunn-Minkowski from the credited LTS file for mo-294882.
Scaling gives the additive estimate for lower bounds on fifth roots. -/
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace IsoK

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L74-L102 (via LTS Wiki)
lemma bm_one_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (nA : A.Nonempty) (nB : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  have ha : sSup A ∈ A := hA.sSup_mem nA
  have hb : sInf B ∈ B := hB.sInf_mem nB
  set a := sSup A
  set b := sInf B
  have h1 : volume ((fun x => x + b) '' A) = volume A := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have h2 : volume ((fun x => x + a) '' B) = volume B := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have hdisj : AEDisjoint volume ((fun x => x + b) '' A) ((fun x => x + a) '' B) := by
    have hsub : ((fun x => x + b) '' A) ∩ ((fun x => x + a) '' B) ⊆ {a + b} := by
      rintro x ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwx⟩⟩
      have h3 : u ≤ a := le_csSup hA.bddAbove hu
      have h4 : b ≤ w := csInf_le hB.bddBelow hw
      simp only [mem_singleton_iff]
      simp only at hwx
      linarith
    exact measure_mono_null hsub (by simp)
  have hm : NullMeasurableSet ((fun x => x + a) '' B) volume :=
    ((hB.image (by fun_prop)).measurableSet).nullMeasurableSet
  calc volume A + volume B = volume ((fun x => x + b) '' A) + volume ((fun x => x + a) '' B) := by
        rw [h1, h2]
    _ = volume (((fun x => x + b) '' A) ∪ ((fun x => x + a) '' B)) := (measure_union₀ hm hdisj).symm
    _ ≤ volume (A + B) := by
        apply measure_mono
        rintro x (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Set.add_mem_add hu hb
        · exact ⟨a, ha, w, hw, add_comm a w⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L105-L147 (via LTS Wiki)
lemma bm_one {S T W : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (nS : S.Nonempty) (nT : T.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : ∀ x ∈ S, ∀ y ∈ T, l * x + (1 - l) * y ∈ W) :
    ENNReal.ofReal l * volume S + ENNReal.ofReal (1 - l) * volume T ≤ volume W := by
  obtain ⟨x0, hx0⟩ := nS
  obtain ⟨y0, hy0⟩ := nT
  have key : ∀ C D : Set ℝ, C ⊆ S → IsCompact C → D ⊆ T → IsCompact D →
      ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D ≤ volume W := by
    intro C D hCS hC hDT hD
    have hC' : IsCompact (insert x0 C) := hC.insert x0
    have hD' : IsCompact (insert y0 D) := hD.insert y0
    have e1 : volume (l • insert x0 C) = ENNReal.ofReal l * volume (insert x0 C) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos hl0]
    have e2 : volume ((1 - l) • insert y0 D) = ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos (sub_pos.2 hl1)]
    calc ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D
        ≤ ENNReal.ofReal l * volume (insert x0 C) + ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
          gcongr <;> exact subset_insert _ _
      _ = volume (l • insert x0 C) + volume ((1 - l) • insert y0 D) := by rw [e1, e2]
      _ ≤ volume (l • insert x0 C + (1 - l) • insert y0 D) :=
          bm_one_compact (hC'.smul l) (hD'.smul (1 - l))
            ((insert_nonempty _ _).smul_set) ((insert_nonempty _ _).smul_set)
      _ ≤ volume W := by
          apply measure_mono
          rintro z ⟨u, ⟨x, hx, rfl⟩, w, ⟨y, hy, rfl⟩, rfl⟩
          have hx' : x ∈ S := by
            rcases hx with rfl | hx
            · exact hx0
            · exact hCS hx
          have hy' : y ∈ T := by
            rcases hy with rfl | hy
            · exact hy0
            · exact hDT hy
          exact h x hx' y hy'
  have eS : ∀ S : Set ℝ, MeasurableSet S →
      volume S = ⨆ K : {K : Set ℝ // K ⊆ S ∧ IsCompact K}, volume (K : Set ℝ) := by
    intro S hS
    rw [hS.measure_eq_iSup_isCompact, iSup_subtype]
    simp only [iSup_and]
  have n1 : Nonempty {K : Set ℝ // K ⊆ S ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  have n2 : Nonempty {K : Set ℝ // K ⊆ T ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [eS S hS, eS T hT, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ENNReal.iSup_add_iSup_le fun i j => key i j i.2.1 i.2.2 j.2.1 j.2.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L150-L179 (via LTS Wiki)
lemma pl_one_norm {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x)
    (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1)
    (fs : ∀ t < 1, ∃ x, t < f x) (gs : ∀ t < 1, ∃ x, t < g x)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ t : ℝ, 0 < t → ∀ x y, t < f x → t < g y → t < h (l * x + (1 - l) * y)) :
    ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall f0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall g0) hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hh.aemeasurable]
  have mf : Measurable fun t : ℝ => volume {x | t < f x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  have mg : Measurable fun t : ℝ => volume {x | t < g x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  rw [← lintegral_const_mul _ mf, ← lintegral_const_mul _ mg,
    ← lintegral_add_left (mf.const_mul _)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine bm_one (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)
      (fs t ht1) (gs t ht1) hl0 hl1 ?_
    intro x hx y hy
    exact H t ht0 x y hx hy
  · have ef : {x | t < f x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (f1 x).trans ht1
    have eg : {x | t < g x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (g1 x).trans ht1
    simp [ef, eg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L181-L184 (via LTS Wiki)
lemma rpow_mul_pair (p q x y : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    (p * x) ^ l * (q * y) ^ (1 - l) = (p ^ l * q ^ (1 - l)) * (x ^ l * y ^ (1 - l)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.2 hl1).le]
  exact mul_mul_mul_comm _ _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L186-L204 (via LTS Wiki)
lemma amgm (a b : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    a ^ l * b ^ (1 - l) ≤ ENNReal.ofReal l * a + ENNReal.ofReal (1 - l) * b := by
  have p1 : ENNReal.ofReal l ≠ 0 := by simpa using hl0
  have p2 : ENNReal.ofReal (1 - l) ≠ 0 := by simpa using hl1
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.mul_top p1, top_add]; exact le_top
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.mul_top p2, add_top]; exact le_top
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hw : l.toNNReal + (1 - l).toNNReal = 1 := by
    rw [← Real.toNNReal_add hl0.le hl1'.le]; simp
  have h := NNReal.geom_mean_le_arith_mean2_weighted l.toNNReal (1 - l).toNNReal a b hw
  rw [Real.coe_toNNReal _ hl0.le, Real.coe_toNNReal _ hl1'.le] at h
  change (a : ℝ≥0∞) ^ l * (b : ℝ≥0∞) ^ (1 - l) ≤
    (l.toNNReal : ℝ≥0∞) * a + ((1 - l).toNNReal : ℝ≥0∞) * b
  rw [← ENNReal.coe_rpow_of_nonneg _ hl0.le, ← ENNReal.coe_rpow_of_nonneg _ hl1'.le]
  exact_mod_cast h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L207-L333 (via LTS Wiki)
lemma pl_one {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {Cf Cg : ℝ≥0∞} (hCf : Cf ≠ ∞) (hCg : Cg ≠ ∞) (bf : ∀ x, f x ≤ Cf) (bg : ∀ x, g x ≤ Cg)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l * x + (1 - l) * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  obtain ⟨a, ea⟩ : ∃ a, a = ⨆ x, f x := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = ⨆ x, g x := ⟨_, rfl⟩
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hCf (ea ▸ iSup_le bf)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top hCg (eb ▸ iSup_le bg)
  have fa : ∀ x, f x ≤ a := fun x => ea ▸ le_iSup f x
  have gb : ∀ x, g x ≤ b := fun x => eb ▸ le_iSup g x
  rcases eq_or_ne a 0 with a0 | a0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (a0 ▸ fa x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl0]
  rcases eq_or_ne b 0 with b0 | b0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (b0 ▸ gb x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl1']
  -- normalisation
  obtain ⟨c, ec⟩ : ∃ c, c = a ^ l * b ^ (1 - l) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by
    rw [ec]
    exact mul_ne_zero (by simp [ENNReal.rpow_eq_zero_iff, a0, ha]) (by
      simp [ENNReal.rpow_eq_zero_iff, b0, hb])
  have ct : c ≠ ∞ := by
    rw [ec]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hl0.le ha)
      (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb)
  have cinv : c⁻¹ = (a⁻¹) ^ l * (b⁻¹) ^ (1 - l) := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ec]
    exact ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hl0.le ha))
  have ua : ∀ x, a⁻¹ * f x ≤ 1 := fun x => by
    calc a⁻¹ * f x ≤ a⁻¹ * a := by gcongr; exact fa x
      _ = 1 := ENNReal.inv_mul_cancel a0 ha
  have ub : ∀ x, b⁻¹ * g x ≤ 1 := fun x => by
    calc b⁻¹ * g x ≤ b⁻¹ * b := by gcongr; exact gb x
      _ = 1 := ENNReal.inv_mul_cancel b0 hb
  have ta : ∀ x, a⁻¹ * f x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ua x)
  have tb : ∀ x, b⁻¹ * g x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ub x)
  have tc : ∀ x, min (c⁻¹ * h x) 1 ≠ ∞ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have key := pl_one_norm (f := fun x => (a⁻¹ * f x).toReal) (g := fun x => (b⁻¹ * g x).toReal)
    (h := fun x => (min (c⁻¹ * h x) 1).toReal)
    (hf.const_mul _).ennreal_toReal (hg.const_mul _).ennreal_toReal
    ((hh.const_mul _).min measurable_const).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ua x))
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ub x))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : a ≤ a * ENNReal.ofReal t := by
        conv_lhs => rw [ea]
        refine iSup_le fun x => ?_
        have h2 : a⁻¹ * f x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (ta x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc f x = a * (a⁻¹ * f x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel a0 ha, one_mul]
          _ ≤ a * ENNReal.ofReal t := by gcongr
      have h3 : a * ENNReal.ofReal t < a * 1 :=
        ENNReal.mul_lt_mul_right a0 ha (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : b ≤ b * ENNReal.ofReal t := by
        conv_lhs => rw [eb]
        refine iSup_le fun x => ?_
        have h2 : b⁻¹ * g x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (tb x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc g x = b * (b⁻¹ * g x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel b0 hb, one_mul]
          _ ≤ b * ENNReal.ofReal t := by gcongr
      have h3 : b * ENNReal.ofReal t < b * 1 :=
        ENNReal.mul_lt_mul_right b0 hb (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    hl0 hl1
    (by
      intro t ht x y hx hy
      have hx' : ENNReal.ofReal t < a⁻¹ * f x := by
        rw [← ENNReal.ofReal_toReal (ta x)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).2 hx
      have hy' : ENNReal.ofReal t < b⁻¹ * g y := by
        rw [← ENNReal.ofReal_toReal (tb y)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hy)).2 hy
      have e0 : ENNReal.ofReal t = ENNReal.ofReal t ^ l * ENNReal.ofReal t ^ (1 - l) := by
        rw [← ENNReal.rpow_add _ _ (by simpa using ht) ENNReal.ofReal_ne_top]
        simp
      have h1 : ENNReal.ofReal t < (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) := by
        conv_lhs => rw [e0]
        exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx' hl0) (ENNReal.rpow_lt_rpow hy' hl1')
      have h2 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ c⁻¹ * h (l * x + (1 - l) * y) := by
        rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
        gcongr
        exact H x y
      have h3 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 := by
        calc (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 ^ l * 1 ^ (1 - l) := by
              gcongr
              · exact ua x
              · exact ub y
          _ = 1 := by simp
      have h4 : ENNReal.ofReal t < min (c⁻¹ * h (l * x + (1 - l) * y)) 1 :=
        h1.trans_le (le_min h2 h3)
      rw [← ENNReal.ofReal_toReal (tc _)] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 h4)
  simp only [ENNReal.ofReal_toReal (ta _), ENNReal.ofReal_toReal (tb _),
    ENNReal.ofReal_toReal (tc _)] at key
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg] at key
  have k2 : c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)) ≤ c⁻¹ * ∫⁻ x, h x := by
    calc c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))
        = (a⁻¹ * ∫⁻ x, f x) ^ l * (b⁻¹ * ∫⁻ x, g x) ^ (1 - l) := by
          rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
      _ ≤ _ := amgm _ _ hl0 hl1
      _ ≤ ∫⁻ x, min (c⁻¹ * h x) 1 := key
      _ ≤ ∫⁻ x, c⁻¹ * h x := lintegral_mono fun x => min_le_left _ _
      _ = c⁻¹ * ∫⁻ x, h x := lintegral_const_mul _ hh
  calc (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)
      = c * (c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]
    _ ≤ c * (c⁻¹ * ∫⁻ x, h x) := by gcongr
    _ = ∫⁻ x, h x := by rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L336-L338 (via LTS Wiki)
def Nice {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  Measurable f ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, f x ≤ C) ∧
    ∃ R : ℝ, ∀ x, f x ≠ 0 → ∀ i, x i ∈ Icc (-R) R

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L341-L415 (via LTS Wiki)
lemma pl_n {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) : ∀ (n : ℕ) (f g h : (Fin n → ℝ) → ℝ≥0∞),
    Nice f → Nice g → Measurable h →
    (∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l • x + (1 - l) • y)) →
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h _ _ _ H
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by simp [volume_pi]
    have hI : ∀ F : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, F x = F 0 := by
      intro F
      rw [lintegral_unique, hv, mul_one]
      exact congrArg F (Subsingleton.elim _ _)
    rw [hI, hI, hI]
    simpa using H 0 0
  | succ n ih =>
    intro f g h hf hg hh H
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have e0 : ∀ (s : ℝ) (y : Fin n → ℝ), e.symm (s, y) 0 = s := fun s y =>
      congrArg Prod.fst (e.apply_symm_apply (s, y))
    have e1 : ∀ (s : ℝ) (y : Fin n → ℝ) (i : Fin n), e.symm (s, y) i.succ = y i := fun s y i =>
      congrFun (congrArg Prod.snd (e.apply_symm_apply (s, y))) i
    have red : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F x = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := by
      intro F hF
      rw [← (he.symm e).lintegral_comp hF, Measure.volume_eq_prod]
      exact lintegral_prod (fun z => F (e.symm z)) (hF.comp e.symm.measurable).aemeasurable
    have meas : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        Measurable fun s : ℝ => ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := fun F hF =>
      (hF.comp e.symm.measurable).lintegral_prod_right'
    have slice : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∀ s : ℝ,
        Nice fun y : Fin n → ℝ => F (e.symm (s, y)) := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩ s
      refine ⟨m.comp (e.symm.measurable.comp measurable_prodMk_left), ⟨C, hC, fun y => bC _⟩,
        R, fun y hy i => ?_⟩
      have := hR _ hy i.succ
      rwa [e1] at this
    have bound : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
        ∀ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) ≤ C := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩
      refine ⟨C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)),
        ENNReal.mul_ne_top hC isCompact_Icc.measure_lt_top.ne, fun s => ?_⟩
      calc ∫⁻ y : Fin n → ℝ, F (e.symm (s, y))
          ≤ ∫⁻ y : Fin n → ℝ, (Icc (fun _ : Fin n => -R) (fun _ => R)).indicator (fun _ => C) y := by
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ Icc (fun _ : Fin n => -R) (fun _ => R)
            · rw [indicator_of_mem hy]; exact bC _
            · rw [indicator_of_notMem hy]
              by_contra hne
              apply hy
              have h2 := hR _ (fun h0 => hne (h0 ▸ le_refl _))
              refine ⟨fun i => ?_, fun i => ?_⟩
              · have := (h2 i.succ).1; rwa [e1] at this
              · have := (h2 i.succ).2; rwa [e1] at this
        _ = C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)) :=
            lintegral_indicator_const measurableSet_Icc _
    obtain ⟨Cf, hCf, bf⟩ := bound f hf
    obtain ⟨Cg, hCg, bg⟩ := bound g hg
    rw [red f hf.1, red g hg.1, red h hh]
    refine pl_one (meas f hf.1) (meas g hg.1) (meas h hh) hCf hCg bf bg hl0 hl1 ?_
    intro s r
    refine ih _ _ _ (slice f hf s) (slice g hg r)
      (hh.comp (e.symm.measurable.comp measurable_prodMk_left)) ?_
    intro x y
    have lin : e.symm (l * s + (1 - l) * r, l • x + (1 - l) • y) =
        l • e.symm (s, x) + (1 - l) • e.symm (r, y) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1]
    rw [lin]
    exact H _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L418-L445 (via LTS Wiki)
lemma bm_mul_pi {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have nice : ∀ A : Set (Fin n → ℝ), IsCompact A → Nice (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
    intro A hA
    obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
    refine ⟨measurable_const.indicator hA.measurableSet, ⟨1, ENNReal.one_ne_top, fun x => ?_⟩,
      R, fun x hx i => ?_⟩
    · exact indicator_le_self' (fun _ _ => zero_le) x
    · have hxA : x ∈ A := by
        by_contra hn
        exact hx (indicator_of_notMem hn _)
      have h1 := (norm_le_pi_norm x i).trans (hR x hxA)
      exact abs_le.1 h1
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  have key := pl_n hl0 hl1 n _ _ ((l • A + (1 - l) • B).indicator (fun _ => (1 : ℝ≥0∞)))
    (nice A hA) (nice B hB) (measurable_const.indicator hS.measurableSet) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem
            (Set.add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))]
          simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.2 hl1), mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0, zero_mul]
        exact zero_le)
  simpa [lintegral_indicator_const, hA.measurableSet, hB.measurableSet, hS.measurableSet] using key

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L448-L448 (via LTS Wiki)
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L450-L460 (via LTS Wiki)
lemma vol_ofLp {n : ℕ} {A : Set (E n)} (hA : MeasurableSet A) :
    volume ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = volume A := by
  have h : ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = (WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  rw [h]
  exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hA.nullMeasurableSet

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7efd8f3e57cd6f861a20bd67e7c66e58bffb7a3/proofs/mo-294882.lean#L463-L472 (via LTS Wiki)
lemma bm_mul {n : ℕ} {A B : Set (E n)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have hc : Continuous (WithLp.ofLp : E n → (Fin n → ℝ)) := PiLp.continuous_ofLp 2 _
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  rw [← vol_ofLp hA.measurableSet, ← vol_ofLp hB.measurableSet, ← vol_ofLp hS.measurableSet]
  refine (bm_mul_pi (hA.image hc) (hB.image hc) hl0 hl1).trans (measure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  exact ⟨l • a + (1 - l) • b,
    Set.add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb), rfl⟩

lemma scale_lower {A : Set (E 5)} {a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal (a ^ 5) ≤ volume A) : 1 ≤ volume (a⁻¹ • A) := by
  rw [Measure.addHaar_smul,finrank_euclideanSpace_fin,abs_of_pos (by positivity)]
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal ((a⁻¹) ^ 5) * ENNReal.ofReal (a ^ 5) := by
      rw [← ENNReal.ofReal_mul (by positivity),inv_pow,inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul_right h _

theorem additive {A B : Set (E 5)} (hA : IsCompact A) (hB : IsCompact B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ENNReal.ofReal (a ^ 5) ≤ volume A)
    (hr : ENNReal.ofReal (b ^ 5) ≤ volume B) :
    ENNReal.ofReal ((a+b)^5) ≤ volume (A+B) := by
  have ht := add_pos ha hb
  have h0 := div_pos ha ht
  have h1 : a/(a+b) < 1 := (div_lt_one ht).mpr (by linarith)
  have he := bm_mul (hA.smul a⁻¹) (hB.smul b⁻¹) h0 h1
  have hz : (1 : ℝ≥0∞) ≤ volume ((a+b)⁻¹ • (A+B)) := by
    refine le_trans ?_ (he.trans (measure_mono ?_))
    · rw [← one_mul (1 : ℝ≥0∞)]
      exact mul_le_mul' (by simpa using ENNReal.rpow_le_rpow (scale_lower ha hl) h0.le)
        (by simpa using ENNReal.rpow_le_rpow (scale_lower hb hr) (sub_nonneg.mpr h1.le))
    · rintro _ ⟨_, ⟨_, ⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      refine ⟨x+y,Set.add_mem_add hx hy,?_⟩
      have e1 : a/(a+b)*a⁻¹ = (a+b)⁻¹ := by field_simp
      have e2 : (1-a/(a+b))*b⁻¹ = (a+b)⁻¹ := by field_simp;ring
      simp only [smul_smul,e1,e2,smul_add]
  rw [Measure.addHaar_smul,finrank_euclideanSpace_fin,abs_of_pos (by positivity)] at hz
  calc
    _ = ENNReal.ofReal ((a+b)^5)*1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal ((a+b)^5)*(ENNReal.ofReal (((a+b)⁻¹)^5)*volume (A+B)) := by gcongr
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_pow,
        mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]
end IsoK

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H2_R2.H1 := by
  intro A B hA hB a b ha hb hl hr
  exact IsoK.additive hA hB ha hb hl hr
