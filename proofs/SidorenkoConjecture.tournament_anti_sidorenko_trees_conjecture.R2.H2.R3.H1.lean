import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3
import Mathlib
/-! Finite sampling and orientation selection for tournament anti-Sidorenko tests. -/
open scoped Classical

namespace TournamentSample
open Digraph Finset
open scoped Classical

def draw {W : Type} (G : Digraph W) {n : ℕ} (f : Fin n → W) : Digraph (Fin n) :=
  ⟨fun i j => G.Adj (f i) (f j) ∨ (f i = f j ∧ i < j)⟩

lemma draw_ok {W : Type} {G : Digraph W} (hg : G.IsTournament)
    {n : ℕ} (f : Fin n → W) : (draw G f).IsTournament := by
  constructor
  · intro i
    simp [draw,hg.1]
  intro i j h
  by_cases he : f i = f j
  · simp only [draw,he,hg.1,false_or,true_and]
    omega
  · simp only [draw,he,Ne.symm he,false_and,or_false]
    exact hg.2 _ _ he

theorem sample {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (e n : ℕ)
    (test : ∀ H : Digraph (Fin n), H.IsTournament →
      2^e * Fintype.card {f : V ↪ Fin n // ∀ x y, D.Adj x y → H.Adj (f x) (f y)} ≤
        n^Fintype.card V)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
    [DecidableRel G.Adj] (hG : G.IsTournament) :
    2^e * D.homCount G * n.descFactorial (Fintype.card V) ≤
      n^Fintype.card V * Fintype.card W ^ Fintype.card V := by
  classical
  let L := Fin n → W
  let R (f : L) := {σ : V ↪ Fin n // ∀ x y, D.Adj x y → (draw G f).Adj (σ x) (σ y)}
  let enc : ((D →g G) × (V ↪ Fin n) × L) → (Σ f : L, R f) × (V → W) :=
    fun ⟨g,σ,f⟩ =>
      let b := Function.extend σ g f
      (⟨b,σ,by
        intro x y h
        left
        dsimp only [b]
        rw [σ.injective.extend_apply,σ.injective.extend_apply]
        exact g.map_adj' h⟩,f ∘ σ)
  have he : Function.Injective enc := by
    rintro ⟨g,σ,f⟩ ⟨g',τ,f'⟩ h
    have eq : σ = τ := congrArg (fun z : (Σ f : L, R f) × (V → W) => z.1.2.val) h
    subst τ
    have h1 : Function.extend σ g f = Function.extend σ g' f' := congrArg (fun z => z.1.1) h
    have h2 : f ∘ σ = f' ∘ σ := congrArg Prod.snd h
    have eg : g.toFun = g'.toFun := by
      funext i
      have hh := congrFun h1 (σ i)
      rwa [σ.injective.extend_apply,σ.injective.extend_apply] at hh
    have ef : f=f' := by
      funext i
      by_cases hi : ∃ x, σ x = i
      · obtain ⟨x,rfl⟩ := hi
        exact congrFun h2 x
      have hh := congrFun h1 i
      rwa [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi] at hh
    subst f'
    cases g; cases g'
    congr
  have hb : 2^e * Fintype.card (Σ f : L, R f) ≤ Fintype.card L * n^Fintype.card V := by
    rw [Fintype.card_sigma,mul_sum]
    refine (sum_le_sum (g := fun _ => n^Fintype.card V)
      (fun f _ => test (draw G f) (draw_ok hG f))).trans ?_
    simp [L]
  have hinj := Fintype.card_le_of_injective enc he
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fun (α := V)] at hinj
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := L))
  unfold homCount
  calc
    _ = 2^e*(Fintype.card (D →g G)*(n.descFactorial (Fintype.card V)*Fintype.card L)) := by ring
    _ ≤ 2^e*(Fintype.card (Σ f : L,R f)*Fintype.card W^Fintype.card V) :=
      Nat.mul_le_mul_left _ hinj
    _ = 2^e*Fintype.card (Σ f : L,R f)*Fintype.card W^Fintype.card V := by ring
    _ ≤ Fintype.card L*n^Fintype.card V*Fintype.card W^Fintype.card V := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

end TournamentSample

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R3.H1 := TournamentSample.sample

