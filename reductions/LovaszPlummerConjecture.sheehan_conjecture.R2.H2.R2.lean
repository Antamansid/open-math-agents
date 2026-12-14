import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2
import Mathlib
/-!
In every rim-preserving spanning subgraph a unique Hamiltonian cycle
forces an even terminal outside the closed G-neighborhood of the start
whenever the closing vertex of the indexed rim has odd degree.
Moreover every deletion set X containing the start and terminal
leaves fewer than |X| components, expressed by component colorings.
H1 generalizes @danwahl's lollipop proof in the sibling R1 reduction.
H2 is a path separator estimate. H3 is the remaining structural case.
-/
namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ∀ (H' : SimpleGraph V) [DecidableRel H'.Adj], H' ≤ G →
    (∀ x y, s(x, y) ∈ c.edges → H'.Adj x y) →
    ∀ (h3 : 3 ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V) (a : V),
    e ⟨0, by omega⟩ = a →
    (∀ x y, s(x,y) ∈ c.edges ↔
      (∃ i : ℕ, ∃ hi : i+1 < Fintype.card V,
        s(x,y) = s(e ⟨i,by omega⟩,e ⟨i+1,hi⟩)) ∨
      s(x,y) = s(e ⟨Fintype.card V-1,by omega⟩,a)) →
    Odd (H'.degree (e ⟨Fintype.card V-1,by omega⟩)) →
    (∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset) ∨
    (∃ p : Fin (Fintype.card V) → V, Function.Bijective p ∧
      p ⟨0,by omega⟩ = a ∧ p ⟨1,by omega⟩ = e ⟨1,by omega⟩ ∧
      (∀ i : ℕ, ∀ hi : i+1 < Fintype.card V, H'.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      Even (H'.degree (p ⟨Fintype.card V-1,by omega⟩)) ∧
      ¬G.Adj (p ⟨Fintype.card V-1,by omega⟩) a)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H' : SimpleGraph V) (n : ℕ) (h3 : 3 ≤ n)
    (p : Fin n → V), Function.Bijective p →
    (∀ i : ℕ, ∀ hi : i+1 < n, H'.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) →
    ∀ a u : V, p ⟨0,by omega⟩ = a → p ⟨n-1,by omega⟩ = u →
      ∀ (X : Finset V), a ∈ X → u ∈ X → ∀ f : V → V,
        (∀ x y, x ∉ X → y ∉ X → H'.Adj x y → f x = f y) →
        (Xᶜ.image f).card < X.card

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ¬ (G \ c.toSubgraph.spanningCoe).Connected →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    (∀ (H' : SimpleGraph V) [DecidableRel H'.Adj], H' ≤ G →
    (∀ x y, s(x, y) ∈ c.edges → H'.Adj x y) →
    ∀ (h3 : 3 ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V) (a : V),
    e ⟨0, by omega⟩ = a →
    (∀ x y, s(x,y) ∈ c.edges ↔
      (∃ i : ℕ, ∃ hi : i+1 < Fintype.card V,
        s(x,y) = s(e ⟨i,by omega⟩,e ⟨i+1,hi⟩)) ∨
      s(x,y) = s(e ⟨Fintype.card V-1,by omega⟩,a)) →
    Odd (H'.degree (e ⟨Fintype.card V-1,by omega⟩)) →
    ∃ u : V, u ≠ a ∧ u ≠ e ⟨1,by omega⟩ ∧ Even (H'.degree u) ∧ ¬G.Adj u a ∧
      ∀ (X : Finset V), a ∈ X → u ∈ X → ∀ f : V → V,
        (∀ x y, x ∉ X → y ∉ X → H'.Adj x y → f x = f y) →
        (Xᶜ.image f).card < X.card) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → H3 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2.H2 := by
  intro endpoint separator residual V _ _ G _ h4 v c hc hd hs hx
  by_contra hn
  apply hn
  apply residual G h4 v c hc hd hs hx
  intro H' _ hle hr h3 e a he hedge ho
  obtain ⟨p,hp,h0,h1,hstep,hev,hna⟩ :=
    (endpoint G v c hc H' hle hr h3 e a he hedge ho).resolve_left hn
  let j : Fin (Fintype.card V) := ⟨Fintype.card V-1,by omega⟩
  refine ⟨p j,?_,?_,hev,hna,separator H' _ h3 p hp hstep a (p j) h0 rfl⟩
  · intro h
    have := congrArg Fin.val (hp.1 (h.trans h0.symm))
    dsimp [j] at this
    omega
  · intro h
    have := congrArg Fin.val (hp.1 (h.trans h1.symm))
    dsimp [j] at this
    omega

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2
