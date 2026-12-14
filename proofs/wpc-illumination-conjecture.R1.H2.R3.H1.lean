import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R3
import Mathlib
open OMA.S_wpc_illumination_conjecture (CoveredBy)

namespace NetCover
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem helly (n : ℕ) (K : Set (E n)) (hK : Convex ℝ K)
    (s : ℝ) (T : Finset (E n))
    (h : ∀ D ⊆ T, D.card ≤ n+1 → ∃ v, ∀ x ∈ D, ∃ y ∈ K, s • y + v = x) :
    ∃ v, ∀ x ∈ T, ∃ y ∈ K, s • y + v = x := by
  let F (x : E n) := {v : E n | ∃ y ∈ K, s • y + v = x}
  have hcx (x : E n) (_ : x ∈ T) : Convex ℝ (F x) := by
    rintro u ⟨y,hy,rfl⟩ v ⟨z,hz,he⟩ a b ha hb hab
    refine ⟨a • y + b • z,hK hy hz ha hb hab,?_⟩
    calc
      _ = a • (s • y + u) + b • (s • z + v) := by module
      _ = _ := by rw [he,← add_smul,hab,one_smul]
  have hfin (D : Finset (E n)) (hd : D ⊆ T) (hc : D.card ≤ Module.finrank ℝ (E n)+1) :
      (⋂ x ∈ D, F x).Nonempty := by
    obtain ⟨v,hv⟩ := h D hd (by simpa [E] using hc)
    exact ⟨v,Set.mem_iInter₂.mpr hv⟩
  obtain ⟨v,hv⟩ := Convex.helly_theorem' hcx hfin
  exact ⟨v,Set.mem_iInter₂.mp hv⟩

end NetCover

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1_H2_R3.H1 := NetCover.helly

