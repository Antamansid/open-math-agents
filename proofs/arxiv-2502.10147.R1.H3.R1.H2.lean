import OMAReductions.R_arxiv_2502_10147_R1_H3_R1
/-! Kempe swaps on disagreement components. -/
open OMA.S_arxiv_2502_10147 Relation
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/arxiv-2502.10147.R1.H1.lean#L19-L83 (via LTS Wiki)
private lemma exists_kempeStep {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (root : {v : Fin n | c v = a ∨ c v = b}) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧
      (∀ v : Fin n,
        let onComp := ∃ hv : v ∈ {w | c w = a ∨ c w = b},
          (G.induce {w | c w = a ∨ c w = b}).Reachable root ⟨v, hv⟩
        (onComp → c' v = Equiv.swap a b (c v)) ∧
        (¬ onComp → c' v = c v)) := by
  classical
  let allowed : Set (Fin n) := {w | c w = a ∨ c w = b}
  let onComp (v : Fin n) : Prop :=
    ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
  let f : Fin n → Fin k := fun v => if onComp v then Equiv.swap a b (c v) else c v
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv hEq
    dsimp only [f] at hEq
    by_cases hu : onComp u <;> by_cases hv : onComp v
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv ((Equiv.swap a b).injective hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hu with ⟨hu_mem, hu_reach⟩
      have hcu : c u = a ∨ c u = b := hu_mem
      have hcv_mem : v ∈ allowed := by
        rcases hcu with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq.symm
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq.symm
      apply hv
      refine ⟨hcv_mem, hu_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hv with ⟨hv_mem, hv_reach⟩
      have hcv : c v = a ∨ c v = b := hv_mem
      have hcu_mem : u ∈ allowed := by
        rcases hcv with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq
      apply hu
      refine ⟨hcu_mem, hv_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv.symm
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv hEq
  let c' : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
  refine ⟨c', ⟨a, b, hab, root, ?_⟩, ?_⟩
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]


theorem OMA.solution : OMA.R_arxiv_2502_10147_R1_H3_R1.H2 := by
  intro n k G c d R t ht rev
  let S := {v | c v = c t ∨ c v = d t}
  let root : S := ⟨t,Or.inl rfl⟩
  let P := fun x : S => ReflTransGen R t x.val ∧
    ((c x.val = c t ∧ d x.val = d t) ∨ (c x.val = d t ∧ d x.val = c t))
  have step {x y : S} (h : (G.induce S).Adj x y) (hx : P x) : P y := by
    have hg : G.Adj x.val y.val := h
    have hne := c.valid hg
    have hy : c y.val = c t ∨ c y.val = d t := y.property
    have hxy : R x.val y.val := ⟨hg, by
      rcases hx.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hy with h₃|h₃ <;> grind⟩
    have hyx : d y.val = c x.val := (rev x.val y.val hx.1 hxy).2
    have hyy : d x.val = c y.val := hxy.2
    refine ⟨hx.1.tail hxy,?_⟩
    rw [hyx,← hyy]
    rcases hx.2 with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
  have follow {x y : S} (w : (G.induce S).Walk x y) (hx : P x) : P y := by
    induction w with
    | nil => exact hx
    | cons h _ ih => exact ih (step h hx)
  obtain ⟨e,he,hs⟩ := exists_kempeStep G c (c t) (d t) ht root
  have repaired (x : Fin n) (hx : x ∈ S) (hr : (G.induce S).Reachable root ⟨x,hx⟩) :
      e x = d x := by
    rw [(hs x).1 ⟨hx,hr⟩]
    obtain ⟨w⟩ := hr
    have hroot : P root := ⟨.refl,Or.inl ⟨rfl,rfl⟩⟩
    rcases (follow w hroot).2 with ⟨a,b⟩|⟨a,b⟩
    · change c x = c t at a
      rw [a,Equiv.swap_apply_left]
      exact b.symm
    · change c x = d t at a
      rw [a,Equiv.swap_apply_right]
      exact b.symm
  refine ⟨e,he,?_,?_⟩
  · intro x hx
    have off : ¬∃ hv : x ∈ S, (G.induce S).Reachable root ⟨x,hv⟩ := by
      rintro ⟨hv,hr⟩
      exact hx (repaired x hv hr)
    exact fun h => hx (((hs x).2 off).trans h)
  exact fun sub => sub (show t ∈ {x | c x ≠ d x} from ht)
    (repaired t root.property (SimpleGraph.Reachable.refl root))
