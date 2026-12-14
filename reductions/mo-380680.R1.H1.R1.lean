import OMAReductions.R_mo_380680_R1
import Mathlib

/-!
Finite consistency criterion for the epimorphism problem.
Fix an ambient group, substitutions, their marked lifts, one separated word z
and a table of candidate Følner representatives. Each test only reads finitely
many membership bits of N. Different tests may give incompatible answers,
and no test requires N to be an actual subgroup.
-/

namespace OMA.R_mo_380680_R1_H1_R1

def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (a b : G →* G)
    (u v : G → G) (z : G) (T : Finset G × ℕ → Finset G),
    Subgroup.closure (S : Set G) = ⊤ ∧
    ∀ (D : Finset G) (E : Finset (Finset G × ℕ)), ∃ N : Set G,
    1 ∈ N ∧ z ∉ N ∧
    (∀ x ∈ D, ∀ y ∈ D, x ∈ N → y ∈ N → x * y ∈ N) ∧
    (∀ x ∈ D, x ∈ N → x⁻¹ ∈ N ∧ a x ∈ N ∧ b x ∈ N ∧ ∀ g ∈ D, g * x * g⁻¹ ∈ N) ∧
    (∀ s ∈ S, (a (u s))⁻¹ * s ∈ N ∧ a (v s) ∈ N ∧ (b (v s))⁻¹ * s ∈ N) ∧
    ∀ p ∈ E, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ N → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ N}.ncard * p.2 < (T p).card

def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G) (a b : G →* G)
    (u v : G → G) (z : G) (T : Finset G × ℕ → Finset G),
    (∀ (D : Finset G) (E : Finset (Finset G × ℕ)), ∃ N : Set G,
    1 ∈ N ∧ z ∉ N ∧
    (∀ x ∈ D, ∀ y ∈ D, x ∈ N → y ∈ N → x * y ∈ N) ∧
    (∀ x ∈ D, x ∈ N → x⁻¹ ∈ N ∧ a x ∈ N ∧ b x ∈ N ∧ ∀ g ∈ D, g * x * g⁻¹ ∈ N) ∧
    (∀ s ∈ S, (a (u s))⁻¹ * s ∈ N ∧ a (v s) ∈ N ∧ (b (v s))⁻¹ * s ∈ N) ∧
    ∀ p ∈ E, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ N → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ N}.ncard * p.2 < (T p).card) →
    ∃ (K : Subgroup G) (_ : K.Normal),
    z ∉ K ∧ K ≤ K.comap a ∧ K ≤ K.comap b ∧
    (∀ s ∈ S, (a (u s))⁻¹ * s ∈ K ∧ a (v s) ∈ K ∧ (b (v s))⁻¹ * s ∈ K) ∧
    ∀ p : Finset G × ℕ, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ K → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ K}.ncard * p.2 < (T p).card

def H3 : Prop :=
  ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal]
    (T : Finset G × ℕ → Finset G),
    (∀ p : Finset G × ℕ, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ K → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ K}.ncard * p.2 < (T p).card) →
    OMA.S_mo_380680.Folner (G ⧸ K)

theorem main : H1 → H2 → H3 → OMA.R_mo_380680_R1.H1 := by
  classical
  rintro ⟨G, inst, S, a, b, u, v, z, T, hS, h⟩ limit descend
  obtain ⟨K, hK, hz, ha, hb, hpre, hT⟩ := limit G S a b u v z T h
  let q := QuotientGroup.mk' K
  have hp : K ≠ ⊤ := fun e => hz (e.symm ▸ Subgroup.mem_top z)
  refine ⟨G ⧸ K, inferInstance, descend G K T hT, (QuotientGroup.nontrivial_iff).mpr hp,
    S.image q, QuotientGroup.map K K a ha, QuotientGroup.map K K b hb, ?_, ?_⟩
  · let A := Subgroup.closure (↑(S.image q) : Set (G ⧸ K))
    have hall : (⊤ : Subgroup G) ≤ A.comap q := by
      rw [← hS]
      exact (Subgroup.closure_le _).mpr fun x hx =>
        Subgroup.subset_closure (Finset.mem_image_of_mem q hx)
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    exact hall (Subgroup.mem_top x)
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h₁,h₂,h₃⟩ := hpre s hs
    exact ⟨⟨q (u s), QuotientGroup.eq.mpr h₁⟩, q (v s),
      (QuotientGroup.eq_one_iff _).mpr h₂, QuotientGroup.eq.mpr h₃⟩

end OMA.R_mo_380680_R1_H1_R1
