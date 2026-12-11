import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2

/-!
The past maximum of m + sigma 0 m is constant until the next strict record.
A lower bound at that next record transfers to the original index. A witness
with positive margin M lies within distance 2 * sqrt(n) - M by pairing divisors.
It remains to consider strict records with no witness in the first M + 12
offsets, split by the divisor count of the predecessor.
-/

namespace DivisorEnvelope

open ArithmeticFunction.sigma Finset

/-- The first future strict record preserves the current envelope until its arrival. -/
theorem future_record (f : ℕ → ℕ) (hf : ∀ i, i ≤ f i) (n : ℕ) :
    ∃ r ≥ n, (∀ i < r, f i < f r) ∧
      ∀ m < r, f m ≤ (range n).sup f := by
  let E := (range n).sup f
  have hex : ∃ r, n ≤ r ∧ E < f r := by
    refine ⟨max n (E+1), le_max_left _ _, ?_⟩
    exact (lt_of_lt_of_le (Nat.lt_succ_self E) (le_max_right _ _)).trans_le (hf _)
  let r := Nat.find hex
  have hr : n ≤ r ∧ E < f r := Nat.find_spec hex
  have hprev (m : ℕ) (hm : m < r) : f m ≤ E := by
    by_cases hmn : m < n
    · exact le_sup (f := f) (mem_range.mpr hmn)
    · apply le_of_not_gt
      intro h
      exact Nat.find_min hex hm ⟨Nat.le_of_not_gt hmn,h⟩
  exact ⟨r, hr.1, fun m hm => (hprev m hm).trans_lt hr.2, hprev⟩

/-- Divergence can be tested only at strict records of the divisor-score sequence. -/
theorem lim_on_records : OMA.R_Erdos647_erdos_647_variants_lim_R2.H3 ↔
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∀ j < n, σ 0 j + j < σ 0 n + n) →
      ∃ m : ℕ, m < n ∧ M ≤ σ 0 m + m - n := by
  constructor
  · intro h M
    obtain ⟨N,hN⟩ := h M
    exact ⟨N, fun n hn _ => hN n hn⟩
  · intro h M
    obtain ⟨N,hN⟩ := h M
    refine ⟨max N 1, fun n hn => ?_⟩
    let f (i : ℕ) := σ 0 i + i
    obtain ⟨r,hr,hrec,hprev⟩ := future_record f (fun i => Nat.le_add_left _ _) n
    obtain ⟨m,hm,hM⟩ := hN r ((le_max_left _ _).trans (hn.trans hr)) hrec
    have H := hprev m hm
    have hne : (range n).Nonempty := ⟨0,mem_range.mpr ((le_max_right _ _).trans hn)⟩
    obtain ⟨j,hj,hE⟩ := exists_mem_eq_sup (range n) hne f
    refine ⟨j,mem_range.mp hj,?_⟩
    change M ≤ f m - r at hM
    change M ≤ f j - n
    omega


end DivisorEnvelope

namespace DivisorEnvelope

open ArithmeticFunction.sigma Finset

theorem divisors_le_double_sqrt (n : ℕ) : σ 0 n ≤ 2 * n.sqrt := by
  rw [ArithmeticFunction.sigma_zero_apply]
  let S := Icc 1 n.sqrt
  have hcard : S.card = n.sqrt := by simp [S, Nat.card_Icc]
  have hs : n.divisors ⊆ S ∪ S.image (fun d => n / d) := by
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    obtain ⟨q,hq⟩ := Nat.dvd_of_mem_divisors hd
    rcases Nat.le_sqrt_of_eq_mul hq with hsmall | hsmall
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpos,hsmall⟩)
    · have hqpos : 0 < q := by
        by_contra! h
        have hz : n = 0 := by rw [hq, Nat.eq_zero_of_le_zero h, mul_zero]
        simp [hz] at hd
      apply mem_union_right
      refine mem_image.mpr ⟨q,mem_Icc.mpr ⟨hqpos,hsmall⟩,?_⟩
      rw [hq,Nat.mul_div_cancel _ hqpos]
  calc
    n.divisors.card ≤ (S ∪ S.image (fun d => n / d)).card := card_le_card hs
    _ ≤ S.card + (S.image (fun d => n / d)).card := card_union_le _ _
    _ ≤ 2 * n.sqrt := by have hi := card_image_le (s := S) (f := fun d => n / d); omega

/-- A positive margin cannot be attained beyond twice the square root of the centre. -/
theorem witness_horizon {n m M : ℕ} (hM : 0 < M) (h : M ≤ σ 0 m + m - n)
    (hm : m < n) : n - m + M ≤ 2 * n.sqrt := by
  have hd := divisors_le_double_sqrt m
  have hs := Nat.sqrt_le_sqrt hm.le
  omega


end DivisorEnvelope

namespace OMA.R_Erdos647_erdos_647_variants_lim_R2_H3_R1

open ArithmeticFunction.sigma DivisorEnvelope

private theorem main_from_large_margin
    (h : ∀ M : ℕ, 3 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
      (∀ j < n, σ 0 j + j < σ 0 n + n) →
      ∃ m : ℕ, m < n ∧ M ≤ σ 0 m + m - n) :
    OMA.R_Erdos647_erdos_647_variants_lim_R2.H3 := by
  apply lim_on_records.mpr
  intro M
  obtain ⟨N,hN⟩ := h (max 3 M) (le_max_left _ _)
  exact ⟨N, fun n hn hr => by
    obtain ⟨m,hm,hvalue⟩ := hN n hn hr
    exact ⟨m,hm,(le_max_right _ _).trans hvalue⟩⟩

/-- The outstanding record indices whose predecessor has at most three divisors. -/
def H1 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
    (∀ j < n, σ 0 j + j < σ 0 n + n) →
    σ 0 (n - 1) ≤ 3 →
    (∀ a : ℕ, 0 < a → a ≤ n → a ≤ M + 12 → σ 0 (n - a) < a + M) →
    ∃ a : ℕ, M + 12 < a ∧ a ≤ n ∧ a + M ≤ 2 * n.sqrt ∧ a + M ≤ σ 0 (n - a)

/-- The outstanding record indices whose predecessor has between four and M divisors. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
    (∀ j < n, σ 0 j + j < σ 0 n + n) →
    4 ≤ σ 0 (n - 1) → σ 0 (n - 1) ≤ M →
    (∀ a : ℕ, 0 < a → a ≤ n → a ≤ M + 12 → σ 0 (n - a) < a + M) →
    ∃ a : ℕ, M + 12 < a ∧ a ≤ n ∧ a + M ≤ 2 * n.sqrt ∧ a + M ≤ σ 0 (n - a)

/-- Advance along a constant envelope to the next record, then use a near or residual witness. -/
theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_lim_R2.H3 := by
  intro h1 h2
  apply main_from_large_margin
  intro M hM
  obtain ⟨N1,hN1⟩ := h1 M hM
  have second : ∃ N : ℕ, ∀ n ≥ N,
      (∀ j < n, σ 0 j + j < σ 0 n + n) →
      4 ≤ σ 0 (n - 1) → σ 0 (n - 1) ≤ M →
      (∀ a : ℕ, 0 < a → a ≤ n → a ≤ M + 12 → σ 0 (n - a) < a + M) →
      ∃ a : ℕ, M + 12 < a ∧ a ≤ n ∧ a + M ≤ 2 * n.sqrt ∧ a + M ≤ σ 0 (n - a) := by
    by_cases h4 : 4 ≤ M
    · exact h2 M h4
    · exact ⟨0,fun _ _ _ hl hu _ => False.elim (h4 (hl.trans hu))⟩
  obtain ⟨N2,hN2⟩ := second
  refine ⟨max 1 (max N1 N2), fun n hn hr => ?_⟩
  have hnpos : 0 < n := (le_max_left 1 _).trans hn
  have finish (a : ℕ) (ha : 0 < a) (han : a ≤ n) (hv : a + M ≤ σ 0 (n - a)) :
      ∃ m : ℕ, m < n ∧ M ≤ σ 0 m + m - n := ⟨n-a,by omega,by omega⟩
  by_cases hnear : ∃ a : ℕ, 0 < a ∧ a ≤ n ∧ a ≤ M + 12 ∧ a + M ≤ σ 0 (n - a)
  · obtain ⟨a,ha,han,_,hv⟩ := hnear
    exact finish a ha han hv
  · have hsmall (a : ℕ) (ha : 0 < a) (han : a ≤ n) (haM : a ≤ M + 12) :=
      lt_of_not_ge (fun hv => hnear ⟨a,ha,han,haM,hv⟩)
    have hpred : σ 0 (n - 1) ≤ M := by have h := hsmall 1 (by decide) hnpos (by omega); omega
    have HN : max N1 N2 ≤ n := (le_max_right 1 _).trans hn
    have hfar : ∃ a : ℕ, M + 12 < a ∧ a ≤ n ∧ a + M ≤ 2 * n.sqrt ∧ a + M ≤ σ 0 (n - a) := by
      by_cases h : σ 0 (n - 1) ≤ 3
      · exact hN1 n ((le_max_left N1 N2).trans HN) hr h hsmall
      · exact hN2 n ((le_max_right N1 N2).trans HN) hr (by omega) hpred hsmall
    obtain ⟨a,ha,han,_,hv⟩ := hfar
    exact finish a (by omega) han hv

/-- Both residuals follow from the original limit, including the upper bound on the gap. -/
theorem residuals_of_limit (h : OMA.R_Erdos647_erdos_647_variants_lim_R2.H3) : H1 ∧ H2 := by
  have residual (M : ℕ) (hM : 0 < M) : ∃ N : ℕ, ∀ n ≥ N,
      (∀ a : ℕ, 0 < a → a ≤ n → a ≤ M + 12 → σ 0 (n - a) < a + M) →
      ∃ a : ℕ, M + 12 < a ∧ a ≤ n ∧ a + M ≤ 2 * n.sqrt ∧ a + M ≤ σ 0 (n - a) := by
    obtain ⟨N,hN⟩ := h M
    refine ⟨N, fun n hn hnear => ?_⟩
    obtain ⟨m,hm,hvalue⟩ := hN n hn
    have hσ : n - m + M ≤ σ 0 m := by omega
    have hsub : n - (n - m) = m := by omega
    have hnear' : M + 12 < n - m := by
      by_contra! hsmall
      have hbad := hnear (n-m) (by omega) (by omega) hsmall
      rw [hsub] at hbad
      omega
    exact ⟨n-m,hnear',by omega,witness_horizon hM hvalue hm, by
      rwa [hsub]⟩
  constructor
  · intro M hM
    obtain ⟨N,hN⟩ := residual M (by omega)
    exact ⟨N,fun n hn _ _ => hN n hn⟩
  · intro M hM
    obtain ⟨N,hN⟩ := residual M (by omega)
    exact ⟨N,fun n hn _ _ _ => hN n hn⟩

end OMA.R_Erdos647_erdos_647_variants_lim_R2_H3_R1
