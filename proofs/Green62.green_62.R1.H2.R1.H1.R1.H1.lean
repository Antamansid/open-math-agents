import OMAReductions.R_Green62_green_62_R1_H2_R1_H1_R1
import Mathlib
/-!
A parity decomposition for Green 62. The signed function agrees with
Liouville on the cube-root rough set, where composites are semiprimes.
The counting identity holds for any finite set, including squares.
-/
namespace RoughParity

open Finset

lemma splitCount (R : Finset ℕ) (p x : ℕ) :
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2
    let C := P.filter fun t => ¬ t.1.Prime ∧ t.2.Prime
    let s := fun i : ℕ => if i.Prime then (-1 : ℤ) else 1
    4 * (C.card : ℤ) + (∑ t ∈ P, s t.1 * s t.2) = P.card := by
  intro P C s
  let f := fun t : ℕ × ℕ => if ¬ t.1.Prime ∧ t.2.Prime then (1:ℤ) else 0
  have hc : ∑ t ∈ P, f t = (C.card : ℤ) := sum_boole _ _
  have hs : ∑ t ∈ P, f t.swap = (C.card : ℤ) := by
    rw [← hc]
    apply sum_equiv (Equiv.prodComm ℕ ℕ)
    · rintro ⟨i,j⟩
      simp only [P,mem_filter,mem_product,Equiv.prodComm_apply,Prod.swap_prod_mk]
      rw [mul_comm (j : ZMod p)]
      tauto
    · intros; rfl
  have hi (t : ℕ × ℕ) : 2 * f t + 2 * f t.swap + s t.1 * s t.2 = 1 := by
    rcases t with ⟨a,b⟩
    by_cases h : a.Prime <;> by_cases k : b.Prime <;> norm_num [s,f,h,k]
  have h := sum_congr (s₁:=P) rfl (fun t _ => hi t)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hc, hs, sum_const,
    nsmul_eq_mul, mul_one] at h
  omega

lemma sumBound (R : Finset ℕ) (p : ℕ) :
    let count := fun x : ℕ => (((R ×ˢ R).filter fun t =>
      (x : ZMod p) = (t.1 : ZMod p) * t.2).filter fun t => ¬ t.1.Prime ∧ t.2.Prime).card
    4 * (∑ x ∈ Ico 1 p, count x) ≤ R.card ^ 2 := by
  intro count
  let A := R.filter fun a => ¬ a.Prime
  let B := R.filter Nat.Prime
  let g := fun t : ℕ × ℕ => ((t.1 : ZMod p) * t.2).val
  have h : ∑ x ∈ Ico 1 p, count x ≤ (A ×ˢ B).card := by
    refine le_trans ?_ (card_filter_le (A ×ˢ B) (fun t => g t ∈ Ico 1 p))
    rw [← sum_card_fiberwise_eq_card_filter (A ×ˢ B) (Ico 1 p) g]
    apply sum_le_sum
    intro x hx
    apply card_le_card
    rintro ⟨a,b⟩ h
    obtain ⟨⟨⟨ha,hb⟩,he⟩,hna,hpb⟩ := by
      simpa only [mem_filter,mem_product] using h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,hna⟩,mem_filter.mpr ⟨hb,hpb⟩⟩,
      by change ((a : ZMod p)*b).val=x; rw [← he,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_Ico.mp hx).2]⟩
  rw [card_product] at h
  have hh : B.card + A.card = R.card := card_filter_add_card_filter_not Nat.Prime
  rw [← hh]
  nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]


/-- Strictly more than one residue in 26 is good, without any condition on R. -/
theorem fraction (R : Finset ℕ) {p : ℕ} (hp : 1 < p) :
    let count := fun x : ℕ => (((R ×ˢ R).filter fun t =>
      (x : ZMod p) = (t.1 : ZMod p) * t.2).filter fun t => ¬ t.1.Prime ∧ t.2.Prime).card
    p-1 < 26 * ((Ico 1 p).filter fun x => 100*((p-1)*count x) ≤ 26*R.card^2).card := by
  intro count
  let ok := fun x : ℕ => 100*((p-1)*count x) ≤ 26*R.card^2
  let B := (Ico 1 p).filter fun x => ¬ok x
  have hc : ((Ico 1 p).filter ok).card + B.card = p-1 := by
    exact (card_filter_add_card_filter_not ok).trans (Nat.card_Ico 1 p)
  have small : 26 * B.card < 25 * (p-1) := by
    rcases B.eq_empty_or_nonempty with h|h
    · rw [h,card_empty]; omega
    obtain ⟨x,hx⟩ := h
    have hu : (∑ _i ∈ B, 26 * R.card^2) < ∑ i ∈ B, 100*((p-1)*count i) := by
      have hh : ∀ i ∈ B, 26 * R.card^2 < 100*((p-1)*count i) :=
        fun i hi => lt_of_not_ge (mem_filter.mp hi).2
      exact sum_lt_sum (fun i hi => (hh i hi).le) ⟨x,hx,hh x hx⟩
    rw [sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at hu
    have hsub : ∑ i ∈ B, count i ≤ ∑ i ∈ Ico 1 p, count i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    have hm : 4 * (∑ i ∈ B, count i) ≤ R.card ^ 2 :=
      (Nat.mul_le_mul_left 4 hsub).trans (sumBound R p)
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (R.card^2))
    nlinarith only [hu, Nat.mul_le_mul_left (p-1) hm]
  change p-1 < 26*((Ico 1 p).filter ok).card
  omega

lemma subsetMixed (R : Finset ℕ) (p x : ℕ) :
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
    let C := P.filter fun t => ¬ t.1.Prime ∧ t.2.Prime
    let semi := P.filter fun t => (t.1/t.1.minFac).Prime
    let S := semi.filter fun t => t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = true
    S.card ≤ C.card := by
  intro P C semi S
  apply card_le_card
  intro t ht
  obtain ⟨hsemi,_,_,hp⟩ := mem_filter.mp ht
  obtain ⟨hm,hc⟩ := mem_filter.mp hsemi
  refine mem_filter.mpr ⟨hm,?_,of_decide_eq_true hp⟩
  intro h
  rw [h.minFac_eq,Nat.div_self h.pos] at hc
  exact Nat.not_prime_one hc

theorem targetFraction (R : Finset ℕ) {p : ℕ} (hp : 1 < p) :
    p-1 < 26 * ((Ico 1 p).filter fun x : ℕ =>
      let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
      let semi := P.filter fun t => (t.1/t.1.minFac).Prime
      let S := semi.filter fun t => t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = true
      100*((p-1)*S.card) ≤ 26*R.card^2).card := by
  apply lt_of_lt_of_le (fraction R hp)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h1, (Nat.mul_le_mul_left 100
    (Nat.mul_le_mul_left (p-1) (subsetMixed R p x))).trans h2⟩

end RoughParity

theorem OMA.solution : OMA.R_Green62_green_62_R1_H2_R1_H1_R1.H1 := RoughParity.splitCount
