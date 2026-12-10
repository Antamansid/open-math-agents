import OMAReductions.R_Erdos588_erdos_588_R2
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Bounded-degree concentration for the rich-line problem

Elekes and Szabó, *On Triple Lines and Cubic Curves*, Theorem 4.3, gives the
sparsity conclusion for a point set on a bounded-degree real algebraic curve.
The structural hypothesis asks for bounded-degree capture of all but a small
fraction of the points of a dense counterconfiguration. Deleting the
uncaptured points loses at most their number times the original point count:
assign each affected line one removed point and a second incident point. The
pair determines the line. All surviving lines remain exactly `k`-rich.

This is an alternative to @AmfixXx's `R1`, which asks for three points of
each line on a curve and retains arbitrary points outside it. Here the
sparsity input has the entire retained point set on the curve.
-/

namespace OMA.R_Erdos588_erdos_588_R2_H3_R2
open Finset Projectivization
open scoped Classical

-- Compare the two-point uniqueness lemma in the merged proof of R2.H1.
private theorem line_eq_of_two {u v w₁ w₂ : Fin 3 → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ∀ t : ℝ, u ≠ t • v)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hw : w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂)
    (h₁u : w₁ ⬝ᵥ u = 0) (h₂u : w₂ ⬝ᵥ u = 0)
    (h₁v : w₁ ⬝ᵥ v = 0) (h₂v : w₂ ⬝ᵥ v = 0) : w₁ = w₂ := by
  by_contra hne
  have hwcross : crossProduct w₁ w₂ ≠ 0 := by
    intro h
    have he := (mk_eq_mk_iff_crossProduct_eq_zero hw₁ hw₂).mpr h
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ w₁ w₂ hw₁ hw₂).mp he
    exact hw hne t ht.symm
  have hu0 : crossProduct (crossProduct w₁ w₂) u = 0 := by
    rw [cross_cross_eq_smul_sub_smul, h₁u, h₂u]
    simp
  have hv0 : crossProduct (crossProduct w₁ w₂) v = 0 := by
    rw [cross_cross_eq_smul_sub_smul, h₁v, h₂v]
    simp
  have he := ((mk_eq_mk_iff_crossProduct_eq_zero hwcross hu).mpr hu0).symm.trans
    ((mk_eq_mk_iff_crossProduct_eq_zero hwcross hv).mpr hv0)
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℝ u v hu hv).mp he
  exact huv t ht.symm

private theorem card_lines_touching {V W U : Finset (Fin 3 → ℝ)} {k : ℕ} (hk : 2 ≤ k)
    (hU : U ⊆ V) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hVprop : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hWk : ∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun v => w ⬝ᵥ v = 0)).card = k)
    (hWprop : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) :
    (W.filter (fun w => ∃ v ∈ U, w ⬝ᵥ v = 0)).card ≤ U.card * V.card := by
  let bad := W.filter (fun w => ∃ v ∈ U, w ⬝ᵥ v = 0)
  have choosePair (w : bad) : ∃ p : U × V, (p.1 : Fin 3 → ℝ) ≠ p.2 ∧
      (w : Fin 3 → ℝ) ⬝ᵥ p.1 = 0 ∧ (w : Fin 3 → ℝ) ⬝ᵥ p.2 = 0 := by
    obtain ⟨hw, u, hu, hwu⟩ := mem_filter.mp w.property
    let L := V.filter (fun v => (w : Fin 3 → ℝ) ⬝ᵥ v = 0)
    have hul : u ∈ L := mem_filter.mpr ⟨hU hu, hwu⟩
    have hcard : (L.erase u).card = k - 1 := by
      rw [card_erase_of_mem hul]
      exact congrArg (· - 1) (hWk w hw).2
    have hpos : 0 < (L.erase u).card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    obtain ⟨hvu, hvl⟩ := mem_erase.mp hv
    obtain ⟨hvV, hwv⟩ := mem_filter.mp hvl
    exact ⟨(⟨u, hu⟩, ⟨v, hvV⟩), hvu.symm, hwu, hwv⟩
  choose pair hpair using choosePair
  have hInj : Function.Injective pair := by
    intro a b hab
    apply Subtype.ext
    have haW := (mem_filter.mp a.property).1
    have hbW := (mem_filter.mp b.property).1
    obtain ⟨hne, ha₁, ha₂⟩ := hpair a
    have hb := hpair b
    rw [← hab] at hb
    have huV := hU (pair a).1.property
    have hvV := (pair a).2.property
    exact line_eq_of_two (hV0 _ huV) (hV0 _ hvV) (hVprop _ huV _ hvV hne)
      (hWk _ haW).1 (hWk _ hbW).1 (hWprop _ haW _ hbW) ha₁ hb.2.1 ha₂ hb.2.2
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective pair hInj

/-- Sparsity for point sets entirely supported on a bounded-degree projective curve. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 → (V.filter (fun v => w ⬝ᵥ v = 0)).card ≤ k) →
      (∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun v => w ⬝ᵥ v = 0)).card = k) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
      ∀ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 → F.totalDegree ≤ D →
        F.IsHomogeneous F.totalDegree → (∀ v ∈ V, MvPolynomial.eval v F = 0) →
        (W.card : ℝ) ≤ δ * (V.card : ℝ)^2

/-- Structural input: a bounded-degree curve covers nearly all points of a dense core. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η ε : ℝ, 0 < η → 0 < ε → ∃ D N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 → (V.filter (fun v => w ⬝ᵥ v = 0)).card ≤ k) →
      (∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun v => w ⬝ᵥ v = 0)).card = k) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
      (∀ v ∈ V, η * (V.card : ℝ) ≤ (W.filter (fun w => w ⬝ᵥ v = 0)).card) →
      η * (V.card : ℝ)^2 < (W.card : ℝ) →
      ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        F.IsHomogeneous F.totalDegree ∧
        ((V.filter (fun v => MvPolynomial.eval v F ≠ 0)).card : ℝ) ≤ ε * (V.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R2.H3 := by
  intro hSparse hConc k hk η hη
  let ε : ℝ := min (η / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεη : ε ≤ η / 2 := min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨D, N₂, hC⟩ := hConc k hk η ε hη hε
  obtain ⟨N₁, hS⟩ := hSparse k hk D (η / 2) (by positivity)
  refine ⟨max (2 * N₁) N₂, ?_⟩
  intro V W hn hV0 hVprop hVcap hWk hWprop hDeg
  simp only [← Matrix.vec3_dotProduct] at hVcap hWk hDeg
  by_contra hnW
  have hWlarge := lt_of_not_ge hnW
  obtain ⟨F, hF0, hFD, hFhom, hCapture⟩ :=
    hC V W ((le_max_right _ _).trans hn) hV0 hVprop hVcap hWk hWprop hDeg hWlarge
  let S := V.filter (fun v => MvPolynomial.eval v F = 0)
  let U := V.filter (fun v => MvPolynomial.eval v F ≠ 0)
  let bad := W.filter (fun w => ∃ v ∈ U, w ⬝ᵥ v = 0)
  let good := W.filter (fun w => ¬ ∃ v ∈ U, w ⬝ᵥ v = 0)
  have hUV : U ⊆ V := filter_subset _ _
  have hSV : S ⊆ V := filter_subset _ _
  have hcardV : S.card + U.card = V.card := card_filter_add_card_filter_not _
  have hcardW : bad.card + good.card = W.card := card_filter_add_card_filter_not _
  have hScard : N₁ ≤ S.card := by
    have hVcard : (2 * N₁ : ℕ) ≤ V.card := (le_max_left _ _).trans hn
    have hVreal : (2 : ℝ) * (N₁ : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVcard
    have hCardReal : (S.card : ℝ) + (U.card : ℝ) = (V.card : ℝ) := by exact_mod_cast hcardV
    have hUhalf := hCapture.trans (mul_le_mul_of_nonneg_right hεhalf (by positivity))
    exact_mod_cast (show (N₁ : ℝ) ≤ (S.card : ℝ) by linarith)
  have hExact (w : Fin 3 → ℝ) (hw : w ∈ good) :
      S.filter (fun v => w ⬝ᵥ v = 0) = V.filter (fun v => w ⬝ᵥ v = 0) := by
    ext v
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hv, _⟩, hInc⟩
      exact ⟨hv, hInc⟩
    · rintro ⟨hv, hInc⟩
      refine ⟨⟨hv, ?_⟩, hInc⟩
      by_contra hOther
      exact (mem_filter.mp hw).2 ⟨v, mem_filter.mpr ⟨hv, hOther⟩, hInc⟩
  have hGoodS := hS S good hScard
    (fun v hv => hV0 v (hSV hv))
    (fun u hu v hv => hVprop u (hSV hu) v (hSV hv))
    (fun w hw => (card_le_card (filter_subset_filter _ hSV)).trans (hVcap w hw))
    (fun w hw => ⟨(hWk w (mem_filter.mp hw).1).1,
      (congrArg Finset.card (hExact w hw)).trans (hWk w (mem_filter.mp hw).1).2⟩)
    (fun w₁ hw₁ w₂ hw₂ => hWprop w₁ (mem_filter.mp hw₁).1 w₂ (mem_filter.mp hw₂).1)
    F hF0 hFD hFhom (fun v hv => (mem_filter.mp hv).2)
  have hGood : (good.card : ℝ) ≤ η / 2 * (V.card : ℝ)^2 := by
    apply hGoodS.trans
    have hCardReal : (S.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast card_le_card hSV
    gcongr
  have hBadNat : bad.card ≤ U.card * V.card :=
    card_lines_touching (by omega) hUV hV0 hVprop hWk hWprop
  have hBadReal : (bad.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hBadNat
  have hBad : (bad.card : ℝ) ≤ η / 2 * (V.card : ℝ)^2 := calc
    (bad.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) := hBadReal
    _ ≤ (ε * (V.card : ℝ)) * (V.card : ℝ) := mul_le_mul_of_nonneg_right hCapture (by positivity)
    _ ≤ (η / 2 * (V.card : ℝ)) * (V.card : ℝ) := by gcongr
    _ = η / 2 * (V.card : ℝ)^2 := by ring
  have hCardWReal : (bad.card : ℝ) + (good.card : ℝ) = (W.card : ℝ) := by exact_mod_cast hcardW
  linarith

end OMA.R_Erdos588_erdos_588_R2_H3_R2
