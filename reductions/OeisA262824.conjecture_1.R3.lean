import FormalConjectures.OEIS.«262824»

-- The same ternary exceptional set is used for all four coefficients.
-- Count nine-point configurations at arbitrary positive spacings, independently
-- of m. One counterexample forces K different configurations in a single block.
namespace OMA.R_OeisA262824_conjecture_1_R3
open Finset
open scoped Classical

/-- A common bounded-shift base for the four coefficients. -/
def H1 : Prop := ∀ m ∈ ({3,4,5,6} : Finset ℕ), ∀ n : ℕ, n < 5308416 →
    ∃ w x y z : ℕ, z ≤ 5 ∧ n = w^2+x^3+2*y^3+m*z^3

/-- Scarcity of patterns in the exceptions to w²+x³+2y³ on cubic blocks.
The spacing need not be a multiple of any prescribed cube. -/
def H2 : Prop :=
  ∀ K : ℕ, 12 ≤ K →
    (((Ico (3072*K^3) (3072*(K+1)^3)) ×ˢ (Icc 1 (6*K^3))).filter
      (fun a => ∀ j : ℕ, j ≤ 8 →
        ¬ ∃ w x y : ℕ, a.1 - a.2*j^3 = w^2+x^3+2*y^3)).card < K

theorem main : H1 → H2 → type_of% @OeisA262824.conjecture_1 := by
  intro small sparse m hm n
  by_cases base : n < 5308416
  · obtain ⟨w,x,y,z,_,e⟩ := small m hm n base
    exact ⟨w,x,y,z,e⟩
  have bounds : 0 < m ∧ m ≤ 6 := by
    simp only [mem_insert,mem_singleton] at hm
    omega
  let P (k : ℕ) := 3072*k^3 ≤ n
  let K := Nat.findGreatest P n
  have start : P 12 := by unfold P; norm_num; omega
  have Klo : 12 ≤ K := Nat.le_findGreatest (by omega) start
  have lo : 3072*K^3 ≤ n := Nat.findGreatest_spec (by omega : 12 ≤ n) start
  have hi : n < 3072*(K+1)^3 := by
    by_contra! h
    have le : K+1 ≤ (K+1)^3 := le_self_pow₀ (by omega) (by decide)
    have H : K+1 ≤ K := Nat.le_findGreatest (by omega) (show P (K+1) from h)
    omega
  let f := fun t : ℕ => (n,m*t^3)
  have inj : Function.Injective f := by
    intro a b he
    have h : m*a^3 = m*b^3 := congrArg Prod.snd he
    exact (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (Nat.mul_left_cancel bounds.1 h)
  by_contra none
  apply (not_le_of_gt (sparse K Klo))
  have card : ((Icc 1 K).image f).card = K := by
    rw [card_image_of_injective _ inj,Nat.card_Icc];omega
  apply card.symm.le.trans
  apply card_le_card
  intro a ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  have step : m*t^3 ≤ 6*K^3 := Nat.mul_le_mul bounds.2 (Nat.pow_le_pow_left ht2 _)
  have pos := Nat.mul_pos bounds.1 (pow_pos ht1 3)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,mem_Icc.mpr ⟨pos,step⟩⟩,?_⟩
  rintro j hj ⟨w,x,y,h⟩
  have le : m*t^3*j^3 ≤ n := by
    have := Nat.mul_le_mul step (Nat.pow_le_pow_left hj 3)
    omega
  apply none
  refine ⟨w,x,y,t*j,?_⟩
  change n - m*t^3*j^3 = _ at h
  rw [mul_pow,← mul_assoc,← h,Nat.sub_add_cancel le]
end OMA.R_OeisA262824_conjecture_1_R3
