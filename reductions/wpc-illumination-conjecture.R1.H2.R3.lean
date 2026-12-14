import OMAReductions.R_wpc_illumination_conjecture_R1
import Mathlib

/-!
A finite Helly test on a single net of a convex body.
A color need only pass translation constraints on groups of n+1 points
or fewer. A net of mesh (1-s)r/2 then suffices for the whole body,
where it contains a ball of radius r. An inscribed polytope within a
strict uniform error less than r/(n+1) suffices by Carathéodory.
-/
namespace OMA.R_wpc_illumination_conjecture_R1_H2_R3

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

def H1 : Prop :=
  ∀ n : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K →
    ∀ s : ℝ, ∀ T : Finset (EuclideanSpace ℝ (Fin n)),
    (∀ D ⊆ T, D.card ≤ n+1 → ∃ v, ∀ x ∈ D, ∃ y ∈ K, s • y + v = x) →
    ∃ v, ∀ x ∈ T, ∃ y ∈ K, s • y + v = x

def H2 : Prop :=
  ∀ n m : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K →
    ∀ a : EuclideanSpace ℝ (Fin n), ∀ r s b : ℝ, 0 < r → Metric.ball a r ⊆ K →
    0 < s → 0 < b → s+b < 1 → ∀ T : Set (EuclideanSpace ℝ (Fin n)),
    (∀ x ∈ K, ∃ t ∈ T, dist x t < b*r) →
    (∃ v : Fin m → EuclideanSpace ℝ (Fin n), ∀ t ∈ T, ∃ i, ∃ y ∈ K, s • y + v i = t) →
    CoveredBy K m

def H3 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K →
    ∀ u : Fin m → EuclideanSpace ℝ (Fin n), Set.range u ⊆ K →
    ∀ x ∈ convexHull ℝ (Set.range u), ∃ i, ∃ y ∈ K,
      (1-1/((n:ℝ)+1)) • y + (1/((n:ℝ)+1)) • u i = x

def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K →
    ¬ (∃ a : EuclideanSpace ℝ (Fin n), ∃ r b : ℝ, 0 < r ∧ Metric.ball a r ⊆ K ∧
      0 < b ∧ b < 1/((n:ℝ)+1) ∧ ∃ u : Fin (2^n-1) → EuclideanSpace ℝ (Fin n),
      Set.range u ⊆ K ∧ ∀ x ∈ K, ∃ t ∈ convexHull ℝ (Set.range u), dist x t < b*r) →
    ∃ a : EuclideanSpace ℝ (Fin n), ∃ r s : ℝ, 0 < r ∧ Metric.ball a r ⊆ K ∧
      0 < s ∧ s < 1 ∧ ∃ T : Finset (EuclideanSpace ℝ (Fin n)), (↑T : Set _) ⊆ K ∧
      (∀ x ∈ K, ∃ t ∈ T, dist x t < (1-s)*r/2) ∧
      ∃ χ : EuclideanSpace ℝ (Fin n) → Fin (2^n-1),
        ∀ i, ∀ D ⊆ T, D.card ≤ n+1 → (∀ x ∈ D, χ x = i) →
          ∃ v, ∀ x ∈ D, ∃ y ∈ K, s • y + v = x

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_illumination_conjecture_R1.H2 := by
  classical
  intro helly expand poly net n hn K hK hcomp hint hnp
  by_cases near : ∃ a : EuclideanSpace ℝ (Fin n), ∃ r b : ℝ, 0 < r ∧ Metric.ball a r ⊆ K ∧
      0 < b ∧ b < 1/((n:ℝ)+1) ∧ ∃ u : Fin (2^n-1) → EuclideanSpace ℝ (Fin n),
      Set.range u ⊆ K ∧ ∀ x ∈ K, ∃ t ∈ convexHull ℝ (Set.range u), dist x t < b*r
  · obtain ⟨a,r,b,hr,hball,hb,hb',u,hu,hnet⟩ := near
    have hs : 0 < 1-1/((n:ℝ)+1) := by
      have : (3:ℝ) ≤ n := by exact_mod_cast hn
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    refine expand n _ K hK a r _ b hr hball hs hb (by linarith) _ hnet ?_
    exact ⟨fun i => (1/((n:ℝ)+1)) • u i,poly n _ (by omega) K hK u hu⟩
  obtain ⟨a,r,s,hr,hball,hs,hs1,T,_,hmesh,χ,hcol⟩ := net n hn K hK hcomp hint hnp near
  refine expand n _ K hK a r s ((1-s)/2) hr hball hs (by linarith) (by linarith) (↑T : Set _) ?_ ?_
  · rwa [show (1-s)/2*r=(1-s)*r/2 by ring]
  have one (i : Fin (2^n-1)) : ∃ v, ∀ x ∈ T.filter (fun x => χ x=i), ∃ y ∈ K, s • y + v = x := by
    refine helly n K hK s _ ?_
    intro D hd hc
    exact hcol i D (hd.trans (Finset.filter_subset _ _)) hc
      (fun x hx => (Finset.mem_filter.mp (hd hx)).2)
  choose v hv using one
  exact ⟨v,fun x hx => ⟨χ x,hv _ _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩⟩

end OMA.R_wpc_illumination_conjecture_R1_H2_R3

