import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2
import Mathlib

/-! A variational formulation of the first threshold ratio.
For an arbitrary graph F, give three points per covered edge and
subtract six per triangle. H1 extracts a graph with one triangle per
edge and at least that many edges. Conversely, every one-triangle
graph scores exactly its edge count. H2 asks for asymptotic comparison
with this unrestricted objective and contains neither threshold.
Compare the capped deletion approach of PR 255425. -/
namespace OMA.R_Erdos600_erdos_600_parts_ii_R2_H1_R2
open Erdos600 SimpleGraph Filter Finset
open scoped Classical Topology

private theorem threshold (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  have large : Erdos600Prop n ((Fintype.card (Sym2 (Fin n)))+1) r := by
    intro G e _
    exact False.elim ((not_lt_of_ge (card_le_univ G.edgeFinset)) e)
  exact Nat.sInf_mem (s := {m : ℕ | Erdos600Prop n m r}) ⟨_,large⟩

private theorem positive (n r : ℕ) : 0 < eFunction n r := by
  by_contra! h
  obtain ⟨e,he,_⟩ := threshold n r (⊥ : SimpleGraph (Fin n))
    (h.trans (Nat.zero_le _)) (by simp)
  simp at he

private theorem witness (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), eFunction n 3 ≤ G.edgeFinset.card+1 ∧
      (∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty) ∧
      (∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card ≤ 2) := by
  have neg : ¬ Erdos600Prop n (eFunction n 3 - 1) 3 := by
    intro prop
    have le : eFunction n 3 ≤ eFunction n 3 - 1 :=
      Nat.sInf_le (s := {m : ℕ | Erdos600Prop n m 3}) prop
    have := positive n 3
    omega
  unfold Erdos600Prop at neg
  push Not at neg
  obtain ⟨G,sz,cov,cap⟩ := neg
  exact ⟨G,by omega,cov,fun e he => by have := cap e he; omega⟩

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      (∀ e ∈ H.edgeFinset, (H.trianglesContaining e).card = 1) ∧
      3 * (G.edgeFinset.filter (fun e => (G.trianglesContaining e).Nonempty)).card ≤
        H.edgeFinset.card + 6 * (G.cliqueFinset 3).card

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty) →
    (∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card ≤ 2) →
    ∃ F : SimpleGraph (Fin n),
      (G.edgeFinset.card : ℝ) ≤ (1+δ) *
        (3 * ((F.edgeFinset.filter (fun e => (F.trianglesContaining e).Nonempty)).card : ℝ)
          - 6 * (F.cliqueFinset 3).card)

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R2.H1 := by
  intro convert approximate
  have mono (n : ℕ) : eFunction n 2 ≤ eFunction n 3 := by
    apply Nat.sInf_le
    intro G e cov
    obtain ⟨x,hx,t⟩ := threshold n 3 G e cov
    exact ⟨x,hx,by omega⟩
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [approximate (ε/2) (by positivity)] with n approx
  obtain ⟨G,sz,cov,cap⟩ := witness n
  obtain ⟨F,bound⟩ := approx G cov cap
  obtain ⟨H,_,one,pay⟩ := convert n F
  have small : H.edgeFinset.card < eFunction n 2 := by
    by_contra! h
    obtain ⟨e,he,t⟩ := threshold n 2 H h
      (fun e he => card_pos.mp (by rw [one e he]; decide))
    rw [one e he] at t
    omega
  have c : 3 * ((F.edgeFinset.filter (fun e => (F.trianglesContaining e).Nonempty)).card : ℝ)
      ≤ H.edgeFinset.card + 6 * ((F.cliqueFinset 3).card : ℝ) := by exact_mod_cast pay
  have u : (H.edgeFinset.card : ℝ) + 1 ≤ eFunction n 2 := by exact_mod_cast small
  have v : (eFunction n 3 : ℝ) ≤ (G.edgeFinset.card : ℝ) + 1 := by exact_mod_cast sz
  have p : 0 < (eFunction n 2 : ℝ) := by exact_mod_cast positive n 2
  have lb : 1 ≤ (eFunction n 3 : ℝ) / (eFunction n 2 : ℝ) := by
    rw [le_div_iff₀ p,one_mul]
    exact_mod_cast mono n
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lb),sub_lt_iff_lt_add,div_lt_iff₀ p]
  nlinarith [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 1+ε/2),
    mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+ε/2)]

end OMA.R_Erdos600_erdos_600_parts_ii_R2_H1_R2

