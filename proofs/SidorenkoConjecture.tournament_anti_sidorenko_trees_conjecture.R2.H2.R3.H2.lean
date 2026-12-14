import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3
import Mathlib
/-! Finite sampling and orientation selection for tournament anti-Sidorenko tests. -/
open scoped Classical

namespace TournamentSample
open Digraph Filter
open scoped Classical Topology

theorem uniform {V : Type} [Fintype V] [DecidableEq V] (P : Digraph V → Prop) (e : ℕ)
    (test : ∀ L : ℕ, ∃ n ≥ L, ∃ D : Digraph V, P D ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        2^e * D.homCount G * n.descFactorial (Fintype.card V) ≤
          n^Fintype.card V * Fintype.card W ^ Fintype.card V) :
    ∃ D : Digraph V, P D ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1/2 : ℝ)^e := by
  let v := Fintype.card V
  have ht := frequently_atTop.mpr test
  obtain ⟨D,hD⟩ := frequently_exists.mp ht
  obtain ⟨_,hP,_⟩ := hD.exists
  refine ⟨D,hP,?_⟩
  intro W _ _ _ G _ hG
  have hpos : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlim : Tendsto (fun n : ℕ => (n.descFactorial v:ℝ)/(n:ℝ)^v) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_descFactorial v)
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp
    positivity
  have hmul := hlim.const_mul ((2:ℝ)^e*D.homCount G)
  rw [mul_one] at hmul
  have hc : (2:ℝ)^e*D.homCount G ≤ (Fintype.card W:ℝ)^v := by
    apply le_of_tendsto_of_frequently hmul
    refine (hD.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro n ⟨⟨_,hb⟩,hn⟩
    change (2:ℝ)^e*D.homCount G*((n.descFactorial v:ℝ)/(n:ℝ)^v) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ((Fintype.card W:ℝ)^v)]
    exact_mod_cast hb G hG
  unfold homDensity
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact hc

end TournamentSample

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3.H2 := TournamentSample.uniform

