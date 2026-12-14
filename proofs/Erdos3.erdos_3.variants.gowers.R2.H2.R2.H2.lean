import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2
import Mathlib
/-! A logarithmic integer bound from the qualitative reciprocal-sum theorem.
Place extremizers on disjoint scales. A progression of length at least
three cannot cross the gaps between blocks. -/
namespace ProgressionBlocks
open Finset Filter
open Set.IsAPOfLengthFree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L74-L82 (via LTS Wiki)
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L84-L88 (via LTS Wiki)
theorem maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L90-L102 (via LTS Wiki)
theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L104-L143 (via LTS Wiki)
theorem maxCard_add_le (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L145-L147 (via LTS Wiki)
theorem maxCard_double_le (k N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (2 * N) ≤ 2 * Set.IsAPOfLengthFree.maxCard k N := by
  simpa only [two_mul] using maxCard_add_le k N N
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.lean#L149-L158 (via LTS Wiki)
theorem dyadic_density_antitone (k : ℕ) :
    Antitone (fun j : ℕ ↦ (Set.IsAPOfLengthFree.maxCard k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  have hnat := maxCard_double_le k (2 ^ j)
  have h : (Set.IsAPOfLengthFree.maxCard k (2 * 2 ^ j) : ℝ) ≤
      2 * (Set.IsAPOfLengthFree.maxCard k (2 ^ j) : ℝ) := by exact_mod_cast hnat
  simp only [pow_succ']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ j)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e5dfbc385da500cdaf02ac8afbc7c62adc938a6/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R2.lean#L57-L92 (via LTS Wiki)
lemma isAPOfLengthFree_iff {A : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


lemma extremal {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ B.card = maxCard k N := by
  let V := {x : ℕ | ∃ B : Finset ℕ, ∃ _ : B ⊆ Icc 1 N, ∃ _ : (B : Set ℕ).IsAPOfLengthFree k, B.card=x}
  have hb : BddAbove V := by
    refine ⟨N,?_⟩
    rintro _ ⟨B,hB,_,rfl⟩
    exact (card_le_card hB).trans_eq (Nat.card_Icc 1 N)
  have he : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [isAPOfLengthFree_iff (by omega : 2 ≤ k)]
    rintro ⟨a,d,_,hs⟩
    simpa using hs 0 (by omega)
  obtain ⟨B,hB,hf,hs⟩ := Nat.sSup_mem (s:=V) ⟨0,∅,empty_subset _,he,rfl⟩ hb
  exact ⟨B,hB,hf,hs⟩

def blocks (B : ℕ → Finset ℕ) : Set ℕ :=
  {x | ∃ j, ∃ b ∈ B j, 3 * 4^j + b = x}

lemma loc {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ Icc 1 (4^i)) {v j : ℕ}
    (hv : v ∈ blocks B) (lo : 4^j < v) (hi : v ≤ 4*4^j) :
    ∃ b ∈ B j, 3*4^j + b = v := by
  obtain ⟨i,b,hb,rfl⟩ := hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp (hB i hb)
  rcases lt_trichotomy i j with h|rfl|h
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) (show i+1 ≤ j by omega)
    rw [pow_succ] at this
    omega
  · exact ⟨b,hb,rfl⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < 4) (show j+1 ≤ i by omega)
    rw [pow_succ] at this
    omega

lemma noCross {k : ℕ} (hk : 3 ≤ k) {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ Icc 1 (4^i))
    (hf : ∀ i, (B i : Set ℕ).IsAPOfLengthFree k) :
    (blocks B).IsAPOfLengthFree k := by
  have hk2 : 2 ≤ k := by omega
  rw [isAPOfLengthFree_iff hk2]
  rintro ⟨a,d,hd,hs⟩
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r+3 := ⟨k-3,by omega⟩
  obtain ⟨j,b,hb,he⟩ := (show ∃ j, ∃ b ∈ B j, 3*4^j+b=a+(r+2)*d from hs (r+2) (by omega))
  obtain ⟨bl,bu⟩ := mem_Icc.mp (hB j hb)
  have upper (i : ℕ) (hi : i ≤ r+2) : a+i*d ≤ 4*4^j := by
    have := Nat.mul_le_mul_right d hi
    omega
  have hprev : 4^j < a+(r+1)*d := by
    rw [Nat.add_mul] at he ⊢
    omega
  obtain ⟨c,hc,hc'⟩ := loc hB (hs (r+1) (by omega)) hprev (upper _ (by omega))
  have hcl := (mem_Icc.mp (hB j hc)).1
  have gap : d ≤ 4^j := by
    rw [Nat.add_mul] at he hc'
    omega
  have all (i : ℕ) (hi : i ≤ r+2) : ∃ b ∈ B j, 3*4^j+b=a+i*d := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨b,hb,he⟩
    | of_succ i hi ih =>
      obtain ⟨b',hb',he'⟩ := ih
      have := (mem_Icc.mp (hB j hb')).1
      rw [Nat.succ_mul i d] at he'
      exact loc hB (hs i (by omega)) (by omega) (upper i (by omega))
  obtain ⟨u,hu,hu'⟩ := all 0 (by omega)
  rw [zero_mul,add_zero] at hu'
  apply (isAPOfLengthFree_iff hk2).mp (hf j)
  refine ⟨u,d,hd,?_⟩
  intro i hi
  obtain ⟨v,hv,hv'⟩ := all i (by omega)
  rwa [show u+i*d=v by omega]


lemma sumScales {k : ℕ} (hk : 3 ≤ k)
    (h : ∀ A : Set ℕ, A.IsAPOfLengthFree k → Summable fun a : A => 1 / (a : ℝ)) :
    Summable (fun j : ℕ => (maxCard k (4^j) : ℝ) / (4:ℝ)^j) := by
  classical
  choose B hB hf hsize using fun j : ℕ => extremal hk (4^j)
  let f : (Σ j, ↥(B j)) → ↥(blocks B) := fun x =>
    ⟨3*4^x.1 + x.2.val, x.1,x.2.val,x.2.property,rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh := congrArg Subtype.val he
    change 3*4^i+x.val = 3*4^j+y.val at hh
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp (hB i x.property)
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp (hB j y.property)
    rcases lt_trichotomy i j with hi|rfl|hi
    · have hlt := Nat.pow_le_pow_right (by decide : 0 < 4) (show i+1 ≤ j by omega)
      rw [pow_succ] at hlt
      omega
    · have hxy : x = y := Subtype.ext (by omega)
      rw [hxy]
    · have hlt := Nat.pow_le_pow_right (by decide : 0 < 4) (show j+1 ≤ i by omega)
      rw [pow_succ] at hlt
      omega
  let g := fun x : (Σ j, ↥(B j)) => 1 / ((f x).val : ℝ)
  have hg : Summable g := (h _ (noCross hk hB hf)).comp_injective inj
  have hu := ((summable_sigma_of_nonneg (f:=g) (by intro x; unfold g; positivity)).mp hg).2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hu.mul_left 4)
  intro j
  change _ ≤ 4 * (∑' x : ↥(B j), g ⟨j,x⟩)
  rw [tsum_fintype, Finset.mul_sum]
  have hl : ∀ x : ↥(B j), 1 / (4:ℝ)^j ≤ 4 * g ⟨j,x⟩ := by
    intro x
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp (hB j x.property)
    have h1 : (0:ℝ) < ((f ⟨j,x⟩).val : ℝ) := by
      change 0 < ((3*4^j + x.val : ℕ) : ℝ)
      positivity
    have h2 : ((f ⟨j,x⟩).val : ℝ) ≤ 4 * (4:ℝ)^j := by
      exact_mod_cast (show 3*4^j+x.val ≤ 4*4^j by omega)
    dsimp only [g]
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) h1).mpr (by simpa using h2)
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hl x)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hsize,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] using hm


lemma logarithmic {k : ℕ}
    (hs : Summable (fun j : ℕ => (maxCard k (4^j) : ℝ) / (4:ℝ)^j))
    (b : ℕ) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, b * maxCard k N * Nat.log 2 N ≤ N := by
  let f := fun j : ℕ => (maxCard k (4^j) : ℝ) / (4:ℝ)^j
  have ht := (tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (8 * (b:ℝ)) by positivity))
  obtain ⟨J,hJ⟩ := ht.exists
  change (∑' i : ℕ, f (i+J)) < 1 / (8 * (b:ℝ)) at hJ
  refine ⟨2^(4*J),?_⟩
  intro N hN
  let m := Nat.log 2 N
  let L := m/2+1-J
  have hn : 0 < N := (Nat.two_pow_pos _).trans_le hN
  have hm : 4*J ≤ m := Nat.le_log_of_pow_le (by decide) hN
  have hl : m ≤ 4*L := by unfold L; omega
  have hun : N ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hd : 2^(m+1) ≤ 2*N := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hn.ne')
  let u := (maxCard k N : ℝ) / (2 * N)
  have he (i : ℕ) (hi : i ∈ range L) : u ≤ f (i+J) := by
    have hu : u ≤ (maxCard k (2^(m+1)) : ℝ) / (2:ℝ)^(m+1) := by
      exact div_le_div₀ (by positivity) (by exact_mod_cast maxCard_monotone k hun)
        (by positivity) (by exact_mod_cast hd)
    have hj : 2*(i+J) ≤ m+1 := by
      rw [mem_range] at hi
      unfold L at hi
      omega
    unfold f
    apply hu.trans
    have hh := dyadic_density_antitone k hj
    dsimp only at hh
    rw [pow_mul,pow_mul,show (2:ℕ)^2=4 by decide,show (2:ℝ)^2=4 by norm_num] at hh
    exact hh
  have hs' : Summable (fun i => f (i+J)) := (summable_nat_add_iff J).mpr hs
  have hh : (L:ℝ)*u < 1/(8*(b:ℝ)) := by
    have hm' := (Finset.sum_le_sum he).trans
      (hs'.sum_le_tsum (range L) (by intro i _; unfold f; positivity))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hm'.trans_lt hJ
  have hr : (b:ℝ)*maxCard k N * m ≤ N := by
    unfold u at hh
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)] at hh
    have hle : (m:ℝ) ≤ 4 * L := by exact_mod_cast hl
    have aux := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (b:ℝ)*maxCard k N)
    nlinarith only [hh,aux]
  exact_mod_cast hr

end ProgressionBlocks

theorem ProgressionBlocks.transfer : ∀ k : ℕ, 3 ≤ k →
    (∀ A : Set ℕ, A.IsAPOfLengthFree k → Summable fun a : A => 1 / (a : ℝ)) →
    ∀ b : ℕ, 0 < b → ∃ N₀ : ℕ, ∀ N ≥ N₀, b * Set.IsAPOfLengthFree.maxCard k N * Nat.log 2 N ≤ N := by
  intro k hk h b hb
  exact logarithmic (sumScales hk h) b hb

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2.H2 := ProgressionBlocks.transfer
