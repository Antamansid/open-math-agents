import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-! Reflect the top component and recover each crossing length on its paired edge. -/

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro V T f q h t hi hb ht hh cover safe
  let S (x : V) := Relation.ReflTransGen (fun a b =>
      f a + f b = q+h ∨ (T.Adj a b ∧
        (¬ ∃ c, T.Adj a c ∧ f b + f c = q+h) ∧
        (¬ ∃ c, T.Adj c b ∧ f a + f c = q+h))) t x
  have top : S t := .refl
  have mirror {a b : V} (ha : S a) (e : f a + f b = q+h) : S b :=
    Relation.ReflTransGen.tail ha (Or.inl e)
  let g (x : V) := if S x then q+h-f x else f x
  have inside {x : V} (hx : S x) : g x = q+h-f x := if_pos hx
  have outside {x : V} (hx : ¬ S x) : g x = f x := if_neg hx
  have separate {a b : V} (ha : S a) (hb' : ¬ S b) (e : g a = g b) : False := by
    rw [inside ha, outside hb'] at e
    have := hb a
    exact hb' (mirror ha (by omega))
  have boundary {a b : V} (hab : T.Adj a b) (ha : S a) (hn : ¬ S b) :
      ∃ u v, T.Adj u v ∧ Nat.dist (g u) (g v) = Nat.dist (f a) (f b) := by
    by_cases right : ∃ c, T.Adj a c ∧ f b + f c = q+h
    · obtain ⟨c,hac,e⟩ := right
      have nc : ¬ S c := fun hc => hn (mirror hc (by omega))
      refine ⟨a,c,hac,?_⟩
      rw [inside ha, outside nc]
      have := hb a
      unfold Nat.dist
      omega
    by_cases left : ∃ c, T.Adj c b ∧ f a + f c = q+h
    · obtain ⟨c,hcb,e⟩ := left
      refine ⟨c,b,hcb,?_⟩
      rw [inside (mirror ha e), outside hn, show q+h-f c = f a by omega]
    exact (hn (Relation.ReflTransGen.tail ha (Or.inr ⟨hab,right,left⟩))).elim
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a b e
    by_cases ha : S a <;> by_cases hc : S b
    · rw [inside ha, inside hc] at e
      have ea := hb a
      have eb := hb b
      exact hi (by omega)
    · exact (separate ha hc e).elim
    · exact (separate hc ha e.symm).elim
    · rw [outside ha, outside hc] at e
      exact hi e
  · intro x
    by_cases hx : S x
    · rw [inside hx]
      have := safe x hx
      omega
    · rw [outside hx]
      have he : f x ≠ f t := fun e => hx (by rw [hi e])
      have := hb x
      omega
  · intro d hd
    obtain ⟨a,b,hab,rfl⟩ := cover d hd
    by_cases ha : S a <;> by_cases hc : S b
    · refine ⟨a,b,hab,?_⟩
      rw [inside ha, inside hc]
      have ea := hb a
      have eb := hb b
      unfold Nat.dist
      omega
    · exact boundary hab ha hc
    · rw [Nat.dist_comm (f a) (f b)]
      exact boundary hab.symm hc ha
    · exact ⟨a,b,hab,by rw [outside ha, outside hc]⟩
