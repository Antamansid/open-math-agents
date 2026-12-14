import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1
import Mathlib

/-! A five-block amplification for triangle-free colourings. -/

namespace TriangleLift
open SimpleGraph Erdos183 Finset

def Good {V K : Type} (f : V → V → K) : Prop :=
  (∀ x y, f x y = f y x) ∧
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x y = f x z → f x y ≠ f y z

def readColour {V K : Type} [DecidableEq V] (d : K) (C : TopEdgeLabeling V K) (x y : V) :=
  if h : x ≠ y then C ⟨s(x,y),h⟩ else d

theorem read_good {V K : Type} [DecidableEq V] (d : K)
    (C : TopEdgeLabeling V K) (hC : C.CliqueFree 3) : Good (readColour d C) := by
  constructor
  · intro x y
    by_cases h : x = y
    · subst y
      rfl
    simp only [readColour,dif_pos h,dif_pos (Ne.symm h)]
    apply congrArg C
    apply Subtype.ext
    exact Sym2.eq_swap
  · intro x y z hxy hxz hyz hx hy
    simp only [readColour,dif_pos hxy,dif_pos hxz,dif_pos hyz] at hx hy
    apply hC (C ⟨s(x,y),hxy⟩) {x,y,z}
    exact is3Clique_triple_iff.mpr ⟨(EdgeLabeling.labelGraph_adj ..).mpr ⟨hxy,rfl⟩,
      (EdgeLabeling.labelGraph_adj ..).mpr ⟨hxz,hx.symm⟩,
      (EdgeLabeling.labelGraph_adj ..).mpr ⟨hyz,hy.symm⟩⟩

theorem avoid {V : Type} [Fintype V] {k n : ℕ} {f : V → V → Fin k}
    (hf : Good f) (hn : n ≤ Fintype.card V) : ¬ ForcesMonochromaticTriangle n k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := V) (by simpa using hn)
  let c : TopEdgeLabeling (Fin n) (Fin k) := fun p =>
    Sym2.lift ⟨fun x y => f (e x) (e y), fun x y => hf.1 _ _⟩ p.val
  intro h
  apply h c
  intro i s hs
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
  obtain ⟨h₁,e₁⟩ := (EdgeLabeling.labelGraph_adj ..).mp hxy
  obtain ⟨h₂,e₂⟩ := (EdgeLabeling.labelGraph_adj ..).mp hxz
  obtain ⟨h₃,e₃⟩ := (EdgeLabeling.labelGraph_adj ..).mp hyz
  exact hf.2 (e x) (e y) (e z) (e.injective.ne h₁.ne) (e.injective.ne h₂.ne)
    (e.injective.ne h₃.ne) (e₁.trans e₂.symm) (e₁.trans e₃.symm)

def pent (x y : Fin 5) : Fin 2 := if x+1 = y ∨ y+1 = x then 0 else 1

theorem pent_good : Good pent := by
  unfold Good
  decide

-- The finite pigeonhole argument below is adapted from @cclyles, generalized to any vertex type.
def B : ℕ → ℕ
  | 0 => 2
  | n+1 => (n+1)*B n+2

theorem two_le_B (k : ℕ) : 2 ≤ B k := by
  cases k <;> simp [B]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/mo-273002.lean#L29-L80 (via LTS Wiki)
theorem ramsey {V : Type} [DecidableEq V] {κ : Type} [DecidableEq κ] (χ : V → V → κ) :
    ∀ (k : ℕ) (C : Finset κ), C.card ≤ k → ∀ T : Finset V, B k ≤ T.card →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → χ a b ∈ C) →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ χ a b = χ b c ∧ χ a b = χ a c := by
  intro k
  induction k with
  | zero =>
    intro C hC T hT hχ
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    have h1 : 1 < T.card := lt_of_lt_of_le (by decide) (le_trans (two_le_B 0) hT)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    have h2 := hχ a ha b hb hab
    rw [hC0] at h2
    simp at h2
  | succ k ih =>
    intro C hC T hT hχ
    have hTpos : 0 < T.card := lt_of_lt_of_le (by decide) (le_trans (two_le_B (k + 1)) hT)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hTpos
    have hmaps : ∀ u ∈ T.erase v, χ v u ∈ C := by
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      exact hχ v hv u hu'.2 (Ne.symm hu'.1)
    have hcard : C.card * (B k - 1) < (T.erase v).card := by
      rw [Finset.card_erase_of_mem hv]
      have hB : B (k + 1) = (k + 1) * B k + 2 := rfl
      have h3 : C.card * (B k - 1) ≤ (k + 1) * (B k - 1) := Nat.mul_le_mul_right _ hC
      have h4 : (k + 1) * (B k - 1) ≤ (k + 1) * B k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    obtain ⟨y, hy, hU⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    obtain ⟨U, hUeq⟩ : ∃ U, U = (T.erase v).filter (fun u => χ v u = y) := ⟨_, rfl⟩
    have hBU : B k ≤ U.card := by
      have h2 := two_le_B k
      have h3 : B k - 1 < U.card := by rw [hUeq]; exact hU
      omega
    have hUT : ∀ u ∈ U, u ∈ T ∧ u ≠ v ∧ χ v u = y := by
      intro u hu
      rw [hUeq] at hu
      have h1 := Finset.mem_filter.mp hu
      have h2 := Finset.mem_erase.mp h1.1
      exact ⟨h2.2, h2.1, h1.2⟩
    by_cases hex : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ χ a b = y
    · obtain ⟨a, ha, b, hb, hab, hc⟩ := hex
      obtain ⟨haT, hav, hva⟩ := hUT a ha
      obtain ⟨hbT, hbv, hvb⟩ := hUT b hb
      exact ⟨v, hv, a, haT, b, hbT, Ne.symm hav, hab, Ne.symm hbv, by rw [hva, hc], by rw [hva, hvb]⟩
    · push Not at hex
      have hC' : (C.erase y).card ≤ k := by
        rw [Finset.card_erase_of_mem hy]; omega
      obtain ⟨a, ha, b, hb, c, hc, h⟩ := ih (C.erase y) hC' U hBU (by
        intro a ha b hb hab
        exact Finset.mem_erase.mpr ⟨hex a ha b hb hab, hχ a (hUT a ha).1 b (hUT b hb).1 hab⟩)
      exact ⟨a, (hUT a ha).1, b, (hUT b hb).1, c, (hUT c hc).1, h⟩

theorem forces_some (k : ℕ) (hk : 0 < k) : ForcesMonochromaticTriangle (B k) k := by
  intro C hc
  let f := readColour ⟨0,hk⟩ C
  have hf : Good f := read_good _ _ hc
  obtain ⟨a,_,b,_,c,_,hab,hbc,hac,h₁,h₂⟩ :=
    ramsey f k univ (by simp) univ (by simp) (by simp)
  exact hf.2 a b c hab hac hbc h₂ h₁

theorem lower {V : Type} [Fintype V] {k : ℕ} (hk : 0 < k)
    {f : V → V → Fin k} (hf : Good f) :
    Fintype.card V < multicolourTriangleRamsey k := by
  by_contra! h
  exact avoid hf h (Nat.sInf_mem (s := {n | ForcesMonochromaticTriangle n k}) ⟨_,forces_some k hk⟩)


def blocks {V W : Type} [DecidableEq W] {k l : ℕ} (f : V → V → Fin k) (g : W → W → Fin l)
    (x y : W × V) : Fin (k+l) :=
  finSumFinEquiv (if x.1 = y.1 then Sum.inl (f x.2 y.2) else Sum.inr (g x.1 y.1))

theorem blocks_good {V W : Type} [DecidableEq W] {k l : ℕ}
    {f : V → V → Fin k} {g : W → W → Fin l} (hf : Good f) (hg : Good g) :
    Good (blocks f g) := by
  constructor
  · intro x y
    simp only [blocks,eq_comm (a := x.1) (b := y.1),hf.1 x.2 y.2,hg.1 x.1 y.1]
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hxy hxz hyz hx hy
    simp only [blocks,Equiv.apply_eq_iff_eq] at hx hy
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        simp at hxy hxz hyz hx hy
        exact hf.2 x y z hxy hxz hyz hx hy
      · simp [hac] at hx
    · by_cases hac : a = c
      · subst c
        simp [hab] at hx
      by_cases hbc : b = c
      · subst c
        simp [hab] at hy
      simp only [if_neg hab,if_neg hac,if_neg hbc,Sum.inr.injEq] at hx hy
      exact hg.2 a b c hab hac hbc hx hy

theorem maximal (k : ℕ) (hk : 0 < k) :
    ∃ f : Fin (multicolourTriangleRamsey k-1) → Fin (multicolourTriangleRamsey k-1) → Fin k,
      Good f := by
  have hp : 1 < multicolourTriangleRamsey k := by
    let f : Fin 1 → Fin 1 → Fin k := fun _ _ => ⟨0,hk⟩
    have hg : Good f := ⟨fun _ _ => rfl,fun x y _ h => (h (Subsingleton.elim x y)).elim⟩
    simpa using lower hk hg
  have h : ¬ ForcesMonochromaticTriangle (multicolourTriangleRamsey k-1) k := by
    intro ht
    have hle : multicolourTriangleRamsey k ≤ multicolourTriangleRamsey k-1 :=
      Nat.sInf_le (s := {n | ForcesMonochromaticTriangle n k}) ht
    omega
  unfold ForcesMonochromaticTriangle at h
  push Not at h
  obtain ⟨C,hC⟩ := h
  exact ⟨_,read_good ⟨0,hk⟩ C hC⟩

theorem product_bound (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (multicolourTriangleRamsey k-1)*(multicolourTriangleRamsey l-1) <
      multicolourTriangleRamsey (k+l) := by
  obtain ⟨_,hf⟩ := maximal k hk
  obtain ⟨_,hg⟩ := maximal l hl
  simpa [mul_comm] using lower (Nat.add_pos_left hk l) (blocks_good hf hg)

theorem amplify (k : ℕ) (hk : 0 < k) (t : ℕ) :
    5^t * (multicolourTriangleRamsey k - 1) < multicolourTriangleRamsey (k+2*t) := by
  have hp : 5 < multicolourTriangleRamsey 2 := by simpa using lower (by decide) pent_good
  induction t with
  | zero =>
    obtain ⟨_,hf⟩ := maximal k hk
    simpa using lower hk hf
  | succ t ih =>
    rw [show k+2*(t+1) = k+2*t+2 by omega,pow_succ',mul_assoc]
    have h := product_bound (k+2*t) 2 (by omega) (by decide)
    rw [mul_comm] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) h

end TriangleLift

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1_H2_R1.H1 := TriangleLift.amplify
