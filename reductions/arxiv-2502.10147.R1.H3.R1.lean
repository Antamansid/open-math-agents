import OMAReductions.R_arxiv_2502_10147_R1
import Mathlib
/-! Localization of Kempe obstructions on the disagreement set.

Point x to a neighbor y when y holds the color wanted at x.
From a mismatch these arcs never leave the mismatches.
A terminal component with only reciprocal arcs is repairable by
one Kempe swap. A color missing from one neighborhood can be attained on the
other side unless at least one of its blockers is locally locked. Thus in a smallest obstruction
each absent color forces a locked neighbor in the other coloring.
Every disagreement can also reach a one-way arc on a directed cycle. -/

namespace OMA.R_arxiv_2502_10147_R1_H3_R1
open OMA.S_arxiv_2502_10147 Relation

def H1 : Prop := ∀ n : ℕ, ∀ R : Fin n → Fin n → Prop, ∀ x : Fin n,
    ∃ t, ReflTransGen R x t ∧ ∀ u, ReflTransGen R t u → ReflTransGen R u t

def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (c d : G.Coloring (Fin k)),
    let R := fun x y => G.Adj x y ∧ d x = c y
    ∀ t, c t ≠ d t →
      (∀ u v, ReflTransGen R t u → R u v → R v u) →
      ∃ e : G.Coloring (Fin k), IsKempeChange G c e ∧
        {x | e x ≠ d x} ⊂ ({x | c x ≠ d x} : Set (Fin n))

def H3 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (c d : G.Coloring (Fin k)),
    ∀ t, c t ≠ d t → ∀ a : Fin k, (∀ y, G.Adj t y → d y ≠ a) →
      (∃ y, G.Adj t y ∧ c y = a ∧ ∀ b, b ≠ a → ∃ z, G.Adj y z ∧ c z = b) ∨
      ∃ e f : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c e ∧
        ReflTransGen (IsKempeChange G) e c ∧
        ReflTransGen (IsKempeChange G) d f ∧ ReflTransGen (IsKempeChange G) f d ∧
        {x | e x ≠ f x} ⊂ ({x | c x ≠ d x} : Set (Fin n))

def H4 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 4 ≤ G.maxDegree → k ≤ G.maxDegree →
    8 + 5 * (G.maxDegree + 1) ≤ 9 * k →
    ∀ c d : G.Coloring (Fin k),
      let R := fun x y => G.Adj x y ∧ d x = c y
      (∀ x, c x ≠ d x → ∀ a, (∀ y, G.Adj x y → d y ≠ a) →
        ∃ y, G.Adj x y ∧ c y = a ∧ ∀ b, b ≠ a → ∃ z, G.Adj y z ∧ c z = b) →
      (∀ x, c x ≠ d x → ∀ a, (∀ y, G.Adj x y → c y ≠ a) →
        ∃ y, G.Adj x y ∧ d y = a ∧ ∀ b, b ≠ a → ∃ z, G.Adj y z ∧ d z = b) →
      (∀ x, c x ≠ d x → ∃ u v, ReflTransGen R x u ∧ R u v ∧
        ¬ R v u ∧ ReflTransGen R v u) →
      ReflTransGen (IsKempeChange G) c d

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2502_10147_R1.H3 := by
  classical
  intro sink swap spare hard n G k tri low high bound
  unfold IsRecolorable
  suffices hh : ∀ m : ℕ, ∀ c d : G.Coloring (Fin k),
      Set.ncard {x | c x ≠ d x} = m → ReflTransGen (IsKempeChange G) c d by
    exact fun c d => hh _ c d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c d hm
    have smaller (e f : G.Coloring (Fin k))
        (h : {x | e x ≠ f x} ⊂ ({x | c x ≠ d x} : Set (Fin n))) :
        ReflTransGen (IsKempeChange G) e f :=
      ih _ (by rw [← hm];exact Set.ncard_lt_ncard h (Set.toFinite _)) e f rfl
    by_contra fail
    apply fail
    apply hard n G k tri low high bound c d
    · intro t h a ha
      rcases spare n k G c d t h a ha with h | ⟨e,f,he,_,_,hf,hsub⟩
      · exact h
      exact False.elim (fail (he.trans ((smaller e f hsub).trans hf)))
    · intro t h a ha
      rcases spare n k G d c t (Ne.symm h) a ha with h | ⟨e,f,_,he,hf,_,hsub⟩
      · exact h
      have hh : {x | f x ≠ e x} ⊂ ({x | c x ≠ d x} : Set (Fin n)) := by
        rw [show {x | f x ≠ e x} = {x | e x ≠ f x} from Set.ext (fun x => ne_comm),
          show {x | c x ≠ d x} = {x | d x ≠ c x} from Set.ext (fun x => ne_comm)]
        exact hsub
      exact False.elim (fail (hf.trans ((smaller f e hh).trans he)))
    intro x hx
    let R := fun u v => G.Adj u v ∧ d u = c v
    obtain ⟨t,hxt,ht⟩ := sink n R x
    have mismatch : c t ≠ d t := by
      suffices hh : ∀ z, ReflTransGen R x z → c z ≠ d z from hh t hxt
      intro z hz
      induction hz with
      | refl => exact hx
      | tail _ h _ => exact fun he => d.valid h.1 (h.2.trans he)
    by_contra nope
    have symm : ∀ u v, ReflTransGen R t u → R u v → R v u := by
      intro u v hu huv
      by_contra h
      exact nope ⟨u,v,hxt.trans hu,huv,h,(ht v (hu.tail huv)).trans hu⟩
    obtain ⟨e,he,hsub⟩ := swap n k G c d t mismatch symm
    exact fail ((ReflTransGen.single he).trans (smaller e d hsub))

end OMA.R_arxiv_2502_10147_R1_H3_R1
