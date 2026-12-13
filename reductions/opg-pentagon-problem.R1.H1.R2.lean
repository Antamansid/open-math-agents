import OMAReductions.R_opg_pentagon_problem_R1
import Mathlib

/-! A cut criterion using implications on just the endpoints T of
monochromatic edges. A positive literal excludes another along a
walk of length three. A negative literal forces the other endpoint
of a monochromatic edge. The shortest path from a literal to its
opposite uses at most |T| steps. The costs 3 and 1 alternate. -/
namespace OMA.R_opg_pentagon_problem_R1_H1_R2
open SimpleGraph Relation
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 2),
    let T := {v : V | ∃ w, G.Adj v w ∧ c v = c w}
    let R := fun x y : T × Bool =>
      y.2 = !x.2 ∧
      (if x.2 then (∃ a b, G.Adj x.1.val a ∧ G.Adj a b ∧ G.Adj b y.1.val)
       else G.Adj x.1.val y.1.val ∧ c x.1.val = c y.1.val)
    let neg := fun x : T × Bool => (x.1,!x.2)
    ¬ Nonempty (G →g cycleGraph 5) →
    G.egirth ≤ ((2*T.ncard+1 : ℕ) : ℕ∞) ∧
      ∃ x, ReflTransGen R x (neg x) ∧ ReflTransGen R (neg x) x

def H2 : Prop :=
  ∃ γ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    (∀ v, (G.neighborSet v).ncard ≤ 3) → (γ : ℕ∞) ≤ G.egirth →
    (∀ c : V → Fin 2, G.egirth ≤
      ((2*Set.ncard {v : V | ∃ w, G.Adj v w ∧ c v = c w}+1 : ℕ) : ℕ∞)) →
    ∃ c : V → Fin 2,
    let T := {v : V | ∃ w, G.Adj v w ∧ c v = c w}
    let R := fun x y : T × Bool =>
      y.2 = !x.2 ∧
      (if x.2 then (∃ a b, G.Adj x.1.val a ∧ G.Adj a b ∧ G.Adj b y.1.val)
       else G.Adj x.1.val y.1.val ∧ c x.1.val = c y.1.val)
    let neg := fun x : T × Bool => (x.1,!x.2)
    ∀ x, ¬ (ReflTransGen R x (neg x) ∧ ReflTransGen R (neg x) x)

theorem main : H1 → H2 → OMA.R_opg_pentagon_problem_R1.H1 := by
  rintro obstruction ⟨γ,search⟩
  refine ⟨γ,?_⟩
  intro V _ G connected noBridge _ _ degree girth
  change Nonempty (G →g cycleGraph 5)
  by_contra no
  obtain ⟨c,ok⟩ := search V G connected noBridge degree girth
    (fun c => (obstruction V G c no).1)
  obtain ⟨x,h⟩ := (obstruction V G c no).2
  exact ok x h

end OMA.R_opg_pentagon_problem_R1_H1_R2

