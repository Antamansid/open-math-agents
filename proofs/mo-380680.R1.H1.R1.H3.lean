import OMAReductions.R_mo_380680_R1_H1_R1
import Mathlib

theorem transport_boundary :
  ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal]
    (T : Finset G × ℕ → Finset G),
    (∀ p : Finset G × ℕ, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ K → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ K}.ncard * p.2 < (T p).card) →
    OMA.S_mo_380680.Folner (G ⧸ K) := by
  classical
  intro G inst K norm T hT S ε hε
  let q := QuotientGroup.mk' K
  choose r hr using QuotientGroup.mk'_surjective K
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  let p := (S.image r, n)
  obtain ⟨hne, hsep, hbd⟩ := hT p
  let F := (T p).image q
  have hc : F.card = (T p).card :=
    Finset.card_image_of_injOn fun x hx y hy e => hsep x hx y hy (QuotientGroup.eq.mp e)
  refine ⟨F, hne.image q, ?_⟩
  intro s hs
  let B := {x ∈ (T p : Set G) | ∀ y ∈ T p, (r s * x)⁻¹ * y ∉ K}
  have fin : B.Finite := (T p).finite_toSet.subset fun x hx => hx.1
  have hb : B.ncard * n < (T p).card := hbd (r s) (Finset.mem_image_of_mem r hs)
  have incl : ((fun x => s * x) '' (F : Set (G ⧸ K))) \ (F : Set (G ⧸ K)) ⊆
      (fun x => s * q x) '' B := by
    rintro y ⟨⟨w, hw, rfl⟩, hbad⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro t ht he
    have eq : q (r s * x) = q t := QuotientGroup.eq.mpr he
    rw [map_mul, show q (r s) = s from hr s] at eq
    exact hbad (Finset.mem_image.mpr ⟨t, ht, eq.symm⟩)
  have hcard := (Set.ncard_le_ncard incl (fin.image _)).trans (Set.ncard_image_le fin)
  rw [hc]
  have hb' : (B.ncard : ℝ) * n < (T p).card := by exact_mod_cast hb
  calc
    _ ≤ (B.ncard : ℝ) := by exact_mod_cast hcard
    _ = B.ncard * (1 : ℝ) := (mul_one _).symm
    _ ≤ B.ncard * ((n : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ hε).mp hn).le (by positivity)
    _ = ε * (B.ncard * (n : ℝ)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hb' hε

theorem OMA.solution : OMA.R_mo_380680_R1_H1_R1.H3 := transport_boundary
