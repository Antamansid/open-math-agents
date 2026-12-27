import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
Relax the reflection obstruction of the ancestor R1.H2.R1. Across a fold
boundary, a pair of edges through one vertex can exchange their lengths if
their other endpoints are mirrors. Such edges can be dropped from the
propagation graph. The mirror links themselves must stay, to preserve injectivity.

For example, take q = 8, h = 2, using vertex labels as names, and edges
01, 35, 03, 04, 38, 06, 07 in increasing order of length. The old graph
reaches 0 along 8-3-0, and the gap cut loses length 7. The new component
is {8,3,7}. Reflecting it sends these labels to 2,7,3 respectively,
exchanges lengths 3 and 7, and preserves every other length.
This compares the tests on one fixed labeling only.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R2

/-- A component avoiding the low labels gives a fold with full length coverage. -/
def H1 : Prop := ∀ {V : Type} (T : SimpleGraph V) (f : V → ℕ) (q h : ℕ) (t : V),
  Function.Injective f → (∀ x, f x ≤ q) → f t = q → h < q →
  (∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d) →
  (∀ x, Relation.ReflTransGen (fun a b =>
      f a + f b = q+h ∨ (T.Adj a b ∧
        (¬ ∃ c, T.Adj a c ∧ f b + f c = q+h) ∧
        (¬ ∃ c, T.Adj c b ∧ f a + f c = q+h))) t x → h < f x) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d

/-- The remaining trees have a low-label path even after the paired edges are removed. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
  T.IsTree →
  let q := T.edgeFinset.card + 1
  let near (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ q) ∧
    (∃ u, f u=0) ∧ (∃ t, f t=q) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b)=d
  let gap (f : V → ℕ) (h : ℕ) := h<q ∧ ∀ x, f x≠h
  let cross (f : V → ℕ) (h : ℕ) (a b : V) := (f a<h ∧ h<f b) ∨ (f b<h ∧ h<f a)
  let cutOK (f : V → ℕ) (h : ℕ) := ∀ a b, T.Adj a b → cross f h a b →
    ∃ u v, T.Adj u v ∧ cross f h u v ∧ Nat.dist (f u) (f v)=q+1-Nat.dist (f a) (f b)
  (∃ f h, near f ∧ gap f h ∧ (q+h)%2=0) →
  (∀ f, near f → ∀ t, f t=q → ∀ h<q,
    ∃ x, Relation.ReflTransGen (fun a b =>
      (T.Adj a b ∧ 2*f a≠q+h ∧ 2*f b≠q+h) ∨ f a+f b=q+h) t x ∧ f x≤h) →
  (∀ f h, near f → gap f h → ¬ cutOK f h) →
  (∀ f h, near f → gap f h → ∀ t, f t=q →
    ∃ x, Relation.ReflTransGen (fun a b =>
      f a + f b = q+h ∨ (T.Adj a b ∧
        (¬ ∃ c, T.Adj a c ∧ f b + f c = q+h) ∧
        (¬ ∃ c, T.Adj c b ∧ f a + f c = q+h))) t x ∧ f x ≤ h) →
  ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ q-1) ∧
    ∀ d ∈ Finset.Icc 1 (q-1), ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b)=d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro fold rest V _ _ T _ ht q near gap cross cut nearEven blocked noCut
  by_contra hn
  apply hn
  apply rest T ht nearEven blocked noCut
  intro f h hf hg t htop
  by_contra hsafe
  exact hn (fold T f q h t hf.1 hf.2.1 htop hg.1 hf.2.2.2.2 (fun x hx => lt_of_not_ge (fun hle => hsafe ⟨x,hx,hle⟩)))

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R2
