import OMAReductions.R_arxiv_2606_30287_R3
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Condition on the coordinates whose weights are at least half the threshold.

For bias above a quarter, four such coordinates suffice unconditionally:
the loss probability is at most that of at most one hit among four trials.
With fewer such coordinates we integrate them out exactly. The remaining
inequality is a finite sum over subsets of the strictly lighter coordinates.
The small-bias case is separated at the range of Theorem 1.4 in
arXiv:2612.12625, which still needs a Lean proof here. -/

open Finset
namespace OMA.R_arxiv_2606_30287_R3_H1_R1
variable {m : ℕ}

private theorem partition (u : Fin m → ℕ) (a b : ℕ) :
    (∑ v : Fin m → Bool, if a ≤ ∑ i, (if v i then u i else 0)
      then ∏ i, (if v i then a else b) else 0) +
    (∑ S ∈ (univ : Finset (Fin m)).powerset, if ∑ i ∈ S, u i < a
      then a^S.card*b^(m-S.card) else 0) = (a+b)^m := by
  let V := (univ : Finset (Fin m)).powerset
  have hw : (∑ v : Fin m → Bool, if a ≤ ∑ i, (if v i then u i else 0)
      then ∏ i, (if v i then a else b) else 0) =
      ∑ S ∈ V, if a ≤ ∑ i ∈ S, u i then a^S.card*b^(m-S.card) else 0 := by
    symm
    apply sum_bij (fun S _ i => decide (i ∈ S))
    · intros; exact mem_univ _
    · intro S _ T _ h
      ext i
      simpa using congrFun h i
    · intro v _
      refine ⟨univ.filter (fun i => v i),mem_powerset.mpr (subset_univ _),?_⟩
      funext i
      simp
    · intro S _
      simp only [decide_eq_true_eq]
      rw [sum_ite_mem,univ_inter,prod_ite]
      have e : (univ.filter (fun i => i ∉ S)) = univ \ S := by ext; simp
      simp only [e,filter_mem_eq_inter,univ_inter,prod_const,card_sdiff_of_subset (subset_univ S),
        card_univ,Fintype.card_fin]
  rw [hw,← sum_add_distrib]
  have h := prod_add (fun _ : Fin m => a) (fun _ => b) univ
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
  split <;> split <;> omega

private theorem total (a b : ℕ) (S : Finset (Fin m)) :
    ∑ T ∈ S.powerset, a^T.card*b^(S.card-T.card) = (a+b)^S.card := by
  have h := prod_add (fun _ : Fin m => a) (fun _ => b) S
  simp only [prod_const] at h
  rw [h]
  refine sum_congr rfl fun T hT => ?_
  rw [card_sdiff_of_subset (mem_powerset.mp hT)]

private theorem splitLoss (u : Fin m → ℕ) (a b : ℕ) (H : Finset (Fin m)) :
    (∑ S ∈ (univ : Finset (Fin m)).powerset, if ∑ i ∈ S, u i < a
      then a^S.card*b^(m-S.card) else 0) =
    ∑ L ∈ Hᶜ.powerset, a^L.card*b^(Hᶜ.card-L.card) *
      ∑ T ∈ H.powerset, if (∑ i ∈ L, u i) + (∑ i ∈ T, u i) < a
        then a^T.card*b^(H.card-T.card) else 0 := by
  simp only [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij' (fun z _ => z.1 ∪ z.2) (fun S _ => (S ∩ Hᶜ,S ∩ H)) ?_ ?_ ?_ ?_ ?_
  · intro z _
    exact mem_powerset.mpr (subset_univ _)
  · intro S _
    simp
  · rintro ⟨L,T⟩ hz
    simp only [mem_product,mem_powerset] at hz
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union,mem_compl]
    · have h1 := fun h : x ∈ L => mem_compl.mp (hz.1 h)
      have h2 := fun h : x ∈ T => hz.2 h
      tauto
    · have h1 := fun h : x ∈ L => mem_compl.mp (hz.1 h)
      have h2 := fun h : x ∈ T => hz.2 h
      tauto
  · intro S _
    ext x
    simp only [mem_union,mem_inter,mem_compl]
    tauto
  · rintro ⟨L,T⟩ hz
    simp only [mem_product,mem_powerset] at hz
    have d : Disjoint L T := disjoint_left.mpr fun _ hl ht => mem_compl.mp (hz.1 hl) (hz.2 ht)
    have h1 := card_le_card hz.1
    have h2 := card_le_card hz.2
    have h3 : H.card + Hᶜ.card = m := by simp
    dsimp only
    rw [sum_union d,card_union_of_disjoint d]
    split
    · rw [show m-(L.card+T.card) = Hᶜ.card-L.card+(H.card-T.card) by omega,pow_add,pow_add]
      ring
    · simp

private theorem singles (u : Fin m → ℕ) (a b c : ℕ) (H : Finset (Fin m))
    (heavy : ∀ i ∈ H, a ≤ 2*u i) :
    (∑ T ∈ H.powerset, if c + (∑ i ∈ T, u i) < a
        then a^T.card*b^(H.card-T.card) else 0) =
    (if c < a then b^H.card else 0) + (H.filter (fun i => c + u i < a)).card *
      (a*b^(H.card-1)) := by
  let one := fun i : Fin m => ({i} : Finset (Fin m))
  let V := insert ∅ (H.image one)
  have sub : V ⊆ H.powerset := by
    intro T ht
    simp only [V,mem_insert,mem_image,one] at ht
    rcases ht with rfl | ⟨i,hi,rfl⟩ <;> simp_all
  rw [← sum_subset sub]
  · have zero : ∅ ∉ H.image one := by simp [one]
    unfold V
    rw [sum_insert zero,sum_image (show Set.InjOn one ↑H from by
      intro i _ j _ he
      simpa only [one,singleton_inj] using he)]
    simp only [sum_empty,add_zero,card_empty,pow_zero,one_mul,Nat.sub_zero,one,
      sum_singleton,card_singleton,pow_one]
    rw [← sum_filter,sum_const,smul_eq_mul]
  · intro T ht hnot
    have hcard : 1 < T.card := by
      by_contra! h
      rcases Nat.eq_zero_or_pos T.card with e|e
      · exact hnot (mem_insert.mpr (Or.inl (card_eq_zero.mp e)))
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
      exact hnot (mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨i,mem_powerset.mp ht (mem_singleton_self _),rfl⟩)))
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hcard
    have h1 := heavy i (mem_powerset.mp ht hi)
    have h2 := heavy j (mem_powerset.mp ht hj)
    have sub2 : ({i,j} : Finset (Fin m)) ⊆ T := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have h3 := sum_le_sum_of_subset_of_nonneg (f:=u) sub2 (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hij] at h3
    rw [if_neg (by omega)]

private theorem enough (u : Fin m → ℕ) (a b : ℕ) (H : Finset (Fin m))
    (heavy : ∀ i ∈ H, a ≤ 2*u i) (four : H.card = 4) (bias : b ≤ 3*a) :
    (a+b)*(∑ S ∈ (univ : Finset (Fin m)).powerset, if ∑ i ∈ S, u i < a
      then a^S.card*b^(m-S.card) else 0) ≤ b*(a+b)^m := by
  have hc : Hᶜ.card + 4 = m := by rw [← four]; simp
  have hpoly : b^4+4*(a*b^3) ≤ b*(a+b)^3 := by
    nlinarith only [Nat.mul_le_mul_right (a*b^2) bias, Nat.zero_le (a^3*b)]
  rw [splitLoss u a b H]
  have hbound (c : ℕ) :
      (∑ T ∈ H.powerset, if c + (∑ i ∈ T, u i) < a
        then a^T.card*b^(H.card-T.card) else 0) ≤ b*(a+b)^3 := by
    rw [singles _ _ _ _ _ heavy,four]
    apply le_trans _ hpoly
    apply Nat.add_le_add
    · split <;> omega
    · exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans four.le)
  calc
    _ ≤ (a+b)*(∑ L ∈ Hᶜ.powerset, a^L.card*b^(Hᶜ.card-L.card) * (b*(a+b)^3)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun L _ => Nat.mul_le_mul_left _ (hbound _))
    _ = _ := by
      rw [← sum_mul,total]
      conv_rhs => rw [← hc,pow_add]
      ring


/-- The small-bias estimate on the dyadic grid. -/
def H1 : Prop :=
  ∀ (m k : ℕ), 0 < m → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → ∑ i, u i = 2 ^ k →
    ∀ a : ℕ, 0 < a → 4 * a ≤ 2 ^ k → (∀ i, u i < a) →
    (∃ i j : Fin m, i ≠ j ∧ a ≤ u i + u j) →
    a * (2 ^ k) ^ m ≤ 2 ^ k * ∑ v : Fin m → Bool,
      if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else 2 ^ k - a) else 0

/-- Only subsets of the lighter coordinates enter this remaining estimate.
The first coefficient corresponds to no heavy hit, the second to exactly one. -/
def H2 : Prop :=
  ∀ (m k : ℕ), 0 < m → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → ∑ i, u i = 2 ^ k →
    ∀ a : ℕ, 0 < a → 3 * a ≤ 2 ^ k → (∀ i, u i < a) →
    (∃ i j : Fin m, i ≠ j ∧ a ≤ u i + u j) →
    2^k < 4*a →
    let b := 2^k-a
    let H := univ.filter (fun i => a ≤ 2*u i)
    1 ≤ H.card → H.card ≤ 3 →
    2^k * (∑ L ∈ Hᶜ.powerset, a^L.card * b^(Hᶜ.card-L.card) *
      ((if (∑ i ∈ L, u i) < a then b^H.card else 0) +
       (H.filter (fun i => (∑ j ∈ L, u j) + u i < a)).card * (a*b^(H.card-1)))) ≤
      b * (2^k)^m

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R3.H1 := by
  intro small few m k hm u hu he a ha h3 hs hp
  rcases le_or_gt (4*a) (2^k) with lo|hi
  · exact small m k hm u hu he a ha lo hs hp
  let H := univ.filter (fun i => a ≤ 2*u i)
  let b := 2^k-a
  have eq : a+b = 2^k := by unfold b; omega
  have heavy (i : Fin m) (h : i ∈ H) : a ≤ 2*u i := (mem_filter.mp h).2
  have bound : 2^k*(∑ S ∈ (univ : Finset (Fin m)).powerset, if ∑ i ∈ S, u i < a
      then a^S.card*b^(m-S.card) else 0) ≤ b*(2^k)^m := by
    rcases le_or_gt 4 H.card with h4|h4
    · obtain ⟨U,hU,hc⟩ := exists_subset_card_eq h4
      have h := enough u a b U (fun i hi => heavy i (hU hi)) hc (by omega)
      rwa [eq] at h
    · have hpos : 1 ≤ H.card := by
        obtain ⟨i,j,_,h⟩ := hp
        apply card_pos.mpr
        by_cases e : a ≤ 2*u i
        · exact ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
        · exact ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
      rw [splitLoss u a b H]
      simp_rw [singles u a b _ H heavy]
      exact few m k hm u hu he a ha h3 hs hp hi hpos (Nat.le_of_lt_succ h4)
  have heq := partition u a b
  rw [eq] at heq
  have key := congrArg (fun z : ℕ => 2^k*z) heq
  rw [mul_add] at key
  have id : a*(2^k)^m + b*(2^k)^m = 2^k*(2^k)^m := by rw [← add_mul,eq]
  change a * (2 ^ k) ^ m ≤ 2 ^ k * ∑ v : Fin m → Bool,
    if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else b) else 0
  omega

end OMA.R_arxiv_2606_30287_R3_H1_R1
