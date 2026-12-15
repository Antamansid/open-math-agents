import FormalConjectures.OEIS.«38107»
import Mathlib
/-! Localization of the nonzero integer lift and disjoint-block cancellation.
For fixed starts and the smaller endpoint there is at most one larger endpoint
in H2, by strict growth of partial sums. -/
namespace OMA.R_OeisA38107_conjecture_R3
open OeisA38107
-- Adapted from: https://github.com/lefttosolve2/open-math-agents/blob/08ee61dff7c8bdebc79adeb2a2ad4d132c85107e/reductions/OeisA38107.conjecture.R2.lean#L138-L195
private lemma ordered_equal_exclusion (f : ℕ → ℝ) (hpos : ∀ i, 2 ≤ i → 0 < f i)
    (hblocks : ∀ l r u v : ℕ, 2 ≤ l → l ≤ r → r < u → u ≤ v →
           (∑ i ∈ Finset.Icc l r, f i) ≠ ∑ i ∈ Finset.Icc u v, f i)
    {j k j' k' : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hj' : 2 ≤ j') (hjk' : j' ≤ k')
    (he : ∑ i ∈ Finset.Icc j k, f i = ∑ i ∈ Finset.Icc j' k', f i) :
    j = j' ∧ k = k' := by
  have contain {l r u v x : ℕ} (hl : 2 ≤ l) (hlu : l ≤ u) (hvr : v ≤ r)
      (hx : x ∈ Finset.Icc l r) (hx' : x ∉ Finset.Icc u v) :
      ∑ i ∈ Finset.Icc u v, f i < ∑ i ∈ Finset.Icc l r, f i := by
    apply Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc hlu hvr) hx hx'
    · exact hpos x (le_trans hl (Finset.mem_Icc.mp hx).1)
    · exact fun i hi _ => (hpos i (le_trans hl (Finset.mem_Icc.mp hi).1)).le
  have first {l r u v : ℕ} (hl : 2 ≤ l) (hlr : l ≤ r) (hlu : l < u) (huv : u ≤ v)
      (h : ∑ i ∈ Finset.Icc l r, f i = ∑ i ∈ Finset.Icc u v, f i) : False := by
    by_cases hvr : v ≤ r
    · exact (contain hl hlu.le hvr (x := l) (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩)
        (by simp only [Finset.mem_Icc]; omega)).ne h.symm
    have hL : Finset.Icc l r \ Finset.Icc u v = Finset.Icc l (min r (u - 1)) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc, le_min_iff]
      omega
    have hR : Finset.Icc u v \ Finset.Icc l r = Finset.Icc (max u (r + 1)) v := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc, max_le_iff]
      omega
    have h' : ∑ i ∈ Finset.Icc l (min r (u - 1)), f i =
        ∑ i ∈ Finset.Icc (max u (r + 1)) v, f i := by
      apply sub_eq_zero.mp
      rw [← hL, ← hR, Finset.sum_sdiff_sub_sum_sdiff, h, sub_self]
    have h1 : l ≤ min r (u - 1) := by omega
    have h2 : min r (u - 1) < max u (r + 1) := by omega
    have h3 : max u (r + 1) ≤ v := by omega
    exact hblocks _ _ _ _ hl h1 h2 h3 h'
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with H | H | H
    · exact (first hj hjk H hjk' he).elim
    · exact H
    · exact (first hj' hjk' H hjk he.symm).elim
  subst j'
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k k' with H | H | H
  · exact ((contain hj le_rfl H.le (x := k') (Finset.mem_Icc.mpr ⟨hjk', le_rfl⟩)
      (by simp only [Finset.mem_Icc]; omega)).ne he).elim
  · exact H
  · exact ((contain hj le_rfl H.le (x := k) (Finset.mem_Icc.mpr ⟨hjk, le_rfl⟩)
      (by simp only [Finset.mem_Icc]; omega)).ne he.symm).elim


def H1 : Prop := ∀ j k u v : ℕ, 2 ≤ j → j ≤ k → 2 ≤ u → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) < 2 ∧
    ((∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) = 1 + (∑ i ∈ Finset.Icc u v, (1:ℝ)/a i) →
      j ≤ 4 ∧ u < 131072 ∧ min k v < 131072)

def H2 : Prop := ∀ j k u v : ℕ, 2 ≤ j → j ≤ k → 2 ≤ u → u ≤ v →
    j ≤ 4 → u < 131072 → min k v < 131072 →
    (∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) ≠ 1 + (∑ i ∈ Finset.Icc u v, (1:ℝ)/a i)

def H3 : Prop := ∀ j k u v : ℕ, 2 ≤ j → j ≤ k → k < u → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1:ℝ)/a i) ≠ (∑ i ∈ Finset.Icc u v, (1:ℝ)/a i)

theorem main : H1 → H2 → H3 → type_of% @OeisA38107.conjecture := by
  intro bounds lifts blocks j k u v hj hk hu hv hf
  let S := fun l r : ℕ => ∑ i ∈ Finset.Icc l r, (1:ℝ)/a i
  have pos (i : ℕ) (hi : 2 ≤ i) : 0 < (1:ℝ)/a i := by
    have H : a 2 ≤ a i :=
      Finset.card_le_card (Nat.primesBelow_mono (Nat.pow_le_pow_left hi _))
    rw [a_2] at H
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < a i by omega))
  have no (l r s t : ℕ) (hl : 2 ≤ l) (hr : l ≤ r) (hs : 2 ≤ s) (ht : s ≤ t) :
      S l r ≠ 1 + S s t := by
    intro e
    obtain ⟨hl',hs',ht'⟩ := (bounds l r s t hl hr hs ht).2 e
    exact lifts l r s t hl hr hs ht hl' hs' ht' e
  have A : S j k < 2 := (bounds _ _ _ _ hj hk hu hv).1
  have B : S u v < 2 := (bounds _ _ _ _ hu hv hj hk).1
  have A' : 0 ≤ S j k := Finset.sum_nonneg fun i _ => by positivity
  have B' : 0 ≤ S u v := Finset.sum_nonneg fun i _ => by positivity
  change Int.fract (S j k) = Int.fract (S u v) at hf
  unfold Int.fract at hf
  have C : (⌊S j k⌋:ℝ) - (⌊S u v⌋:ℝ) < 2 := by linarith
  have D : (⌊S u v⌋:ℝ) - (⌊S j k⌋:ℝ) < 2 := by linarith
  have c : ⌊S j k⌋ - ⌊S u v⌋ < 2 := by exact_mod_cast C
  have d : ⌊S u v⌋ - ⌊S j k⌋ < 2 := by exact_mod_cast D
  have E : S j k = S u v := by
    rcases lt_trichotomy ⌊S j k⌋ ⌊S u v⌋ with h|h|h
    · have h' : (⌊S u v⌋:ℝ) = (⌊S j k⌋:ℝ) + 1 := by exact_mod_cast (by omega : ⌊S u v⌋=⌊S j k⌋+1)
      exact (no u v j k hu hv hj hk (by linarith)).elim
    · rw [h] at hf;linarith
    · have h' : (⌊S j k⌋:ℝ) = (⌊S u v⌋:ℝ) + 1 := by exact_mod_cast (by omega : ⌊S j k⌋=⌊S u v⌋+1)
      exact (no j k u v hj hk hu hv (by linarith)).elim
  exact ordered_equal_exclusion _ pos blocks hj hk hu hv E
end OMA.R_OeisA38107_conjecture_R3
