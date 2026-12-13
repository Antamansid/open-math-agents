import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R2
import Mathlib

namespace SignedFaceLattice

theorem boolDigits (n : ℕ) (b : Fin n → Bool) :
    ∃ m < 2 ^ n, ∀ i : Fin n, decide (m / 2 ^ i.val % 2 = 1) = b i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m, hm, hd⟩ := ih (fun i => b i.succ)
    refine ⟨Nat.bit (b 0) m, ?_, ?_⟩
    · rw [Nat.bit_val, pow_succ]
      cases b 0 <;> simp <;> omega
    · intro i
      rw [← Nat.testBit_eq_decide_div_mod_eq]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.bit_val, Nat.testBit_zero]
        cases b 0 <;> decide
      · simp only [Fin.val_succ, Nat.testBit_succ]
        rw [show Nat.bit (b 0) m / 2 = m from by
          rw [Nat.bit_val]; cases b 0 <;> simp; omega,
          Nat.testBit_eq_decide_div_mod_eq]
        exact hd j

/-- A quotient sign function for any integral lattice of even coordinate
sum, saturated at two. It is constant modulo the lattice and odd on
all vectors of odd sum. -/
theorem quotientSigns {n : ℕ} (R : Set (Fin n → ℤ))
    (he : ∀ r ∈ R, Even (∑ i, r i))
    (hs : ∀ x, x + x ∈ AddSubgroup.closure R → x ∈ AddSubgroup.closure R) :
    ∃ s : (Fin n → ℤ) → Bool,
      (∀ x y, x - y ∈ AddSubgroup.closure R → s x = s y) ∧
      (∀ x, ¬Even (∑ i, x i) → s (-x) = !(s x)) := by
  classical
  let B := AddSubgroup.closure R
  let π := QuotientAddGroup.mk' B
  have evenB : ∀ r ∈ B, Even (∑ i, r i) := by
    intro r hr
    induction hr using AddSubgroup.closure_induction with
    | mem r h => exact he r h
    | zero => simp
    | add x y _ _ hx hy => simpa [Finset.sum_add_distrib] using hx.add hy
    | neg x _ hx => simpa [Finset.sum_neg_distrib] using hx.neg
  let f := fun a : (Fin n → ℤ) ⧸ B => decide (WellOrderingRel a (-a))
  refine ⟨fun x => f (π x), ?_, ?_⟩
  · intro x y h
    have hz : π (x - y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h
    rw [map_sub, sub_eq_zero] at hz
    exact congrArg f hz
  · intro x hx
    have hn : π x ≠ -(π x) := by
      intro h
      have hh : π (x + x) = 0 := by
        rw [map_add, ← eq_neg_iff_add_eq_zero]
        exact h
      exact hx (evenB x (hs x ((QuotientAddGroup.eq_zero_iff _).mp hh)))
    dsimp only [f]
    rw [map_neg, neg_neg]
    rcases trichotomous_of WellOrderingRel (π x) (-(π x)) with h|h|h
    · simp [h, asymm h]
    · exact (hn h).elim
    · simp [h, asymm h]

/-- Extract a bit mask satisfying every signed pair relation in the subgroup,
even when the relations connect only some of the coordinates. -/
theorem maskOfSaturation {n : ℕ} (R : Set (Fin n → ℤ))
    (he : ∀ r ∈ R, Even (∑ i, r i))
    (hs : ∀ x, x + x ∈ AddSubgroup.closure R → x ∈ AddSubgroup.closure R) :
    let e := fun (i j : Fin n) => if j = i then (1 : ℤ) else 0
    let z := fun (i : Fin n) (p : ℕ) => if p % 2 = 1 then -e i else e i
    ∃ m < 2 ^ n, ∀ (i j : Fin n) (p q : ℕ),
      let a := decide (m / 2 ^ i.val % 2 = 1) != decide (p % 2 = 1)
      let b := decide (m / 2 ^ j.val % 2 = 1) != decide (q % 2 = 1)
      (z i p + z j q ∈ R → a ≠ b) ∧ (z i p - z j q ∈ R → a = b) := by
  intro e z
  obtain ⟨s, hsame, hneg⟩ := quotientSigns R he hs
  obtain ⟨m, hm, hd⟩ := boolDigits n (fun i => s (e i))
  have hz (i : Fin n) (p : ℕ) : ¬ Even (∑ k, z i p k) := by
    by_cases h : p % 2 = 1 <;> simp [z, e, h, Finset.sum_neg_distrib]
  have hbit (i : Fin n) (p : ℕ) :
      (decide (m / 2 ^ i.val % 2 = 1) != decide (p % 2 = 1)) = s (z i p) := by
    rw [hd]
    by_cases h : p % 2 = 1
    · simp [z, h, hneg (e i) (by simp [e])]
    · simp [z, h]
  refine ⟨m, hm, ?_⟩
  intro i j p q
  dsimp only
  rw [hbit i p, hbit j q]
  constructor
  · intro h
    have hh := hsame (z i p) (-(z j q)) (AddSubgroup.subset_closure (by simpa using h))
    rw [hneg _ (hz j q)] at hh
    rw [hh]
    cases s (z j q) <;> decide
  · exact fun h => hsame _ _ (AddSubgroup.subset_closure h)

end SignedFaceLattice

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R2.H2 := by
  intro code e z R B hs
  have he (r) (hr : r ∈ R) : Even (∑ i, r i) := by
    obtain ⟨i, j, _, p, _, q, _, _, h⟩ := hr
    have hu (k : Fin code.2.length) (a : ℕ) :
        (∑ l, z k a l) = 1 ∨ (∑ l, z k a l) = -1 := by
      by_cases ha : a % 2 = 1 <;> simp [z, e, ha, Finset.sum_neg_distrib]
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rcases hu i p with h|h <;> rcases hu j q with g|g <;> rw [h,g] <;> norm_num
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      rcases hu i p with h|h <;> rcases hu j q with g|g <;> rw [h,g] <;> norm_num
  obtain ⟨m, hm, hd⟩ := SignedFaceLattice.maskOfSaturation R he hs
  refine ⟨m, hm, ?_⟩
  intro i hi j hj t₁ t₂ hv p hp q hq f₁ f₂ x₀ x₁ x₂ a b hl
  have h := hd ⟨i, hi⟩ ⟨j, hj⟩ p q
  exact ⟨fun hc => h.1 ⟨⟨i, hi⟩, ⟨j, hj⟩, hv, p, hp, q, hq, hl, Or.inl ⟨hc, rfl⟩⟩,
    fun hc => h.2 ⟨⟨i, hi⟩, ⟨j, hj⟩, hv, p, hp, q, hq, hl, Or.inr ⟨hc, rfl⟩⟩⟩
