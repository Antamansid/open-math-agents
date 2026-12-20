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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/arxiv-2502.10147.R1.H1.lean#L87-L118 (via LTS Wiki)
private lemma exists_kempeStep_singleton {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (v : Fin n) (b : Fin k) (hb : c v ≠ b)
    (hno : ∀ u : Fin n, G.Adj v u → c u ≠ b) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧ c' v = b ∧ ∀ u : Fin n, u ≠ v → c' u = c u := by
  let a := c v
  have hroot : v ∈ {w : Fin n | c w = a ∨ c w = b} := Or.inl rfl
  rcases exists_kempeStep G c a b hb ⟨v, hroot⟩ with ⟨c', hkempe, hspec⟩
  have hreach_eq : ∀ {w : Fin n} (hw : w ∈ {u : Fin n | c u = a ∨ c u = b}),
      (G.induce {u : Fin n | c u = a ∨ c u = b}).Reachable ⟨v, hroot⟩ ⟨w, hw⟩ → w = v := by
    intro w hw hreach
    rcases hreach with ⟨walk⟩
    cases walk with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exfalso
      have hadjG : G.Adj v z.1 := hadj
      rcases z.2 with hza | hzb
      · exact c.valid hadjG hza.symm
      · exact hno z.1 hadjG hzb
  refine ⟨c', hkempe, ?_, ?_⟩
  · have hv_comp : ∃ hv : v ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨v, hv⟩ :=
      ⟨hroot, SimpleGraph.Reachable.refl _⟩
    rw [(hspec v).1 hv_comp]
    exact Equiv.swap_apply_left a b
  · intro u hu
    have hu_not : ¬ ∃ hv : u ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨u, hv⟩ := by
      rintro ⟨hu_mem, hreach⟩
      exact hu (hreach_eq hu_mem hreach)
    exact (hspec u).2 hu_not


lemma choose_spare {n k : ℕ} (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin k))
    (v : Fin n) (a : Fin k) (h : ∀ u, G.Adj v u → c u ≠ a) :
    ∃ e : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c e ∧
      ReflTransGen (IsKempeChange G) e c ∧ e v = a ∧ ∀ u, u ≠ v → e u = c u := by
  by_cases he : c v = a
  · exact ⟨c,.refl,.refl,he,fun _ _ => rfl⟩
  obtain ⟨e,hs,hv,hout⟩ := exists_kempeStep_singleton G c v a he h
  have hc : ∀ u, G.Adj v u → e u ≠ c v := by
    intro u hu
    rw [hout u hu.ne.symm]
    exact Ne.symm (c.valid hu)
  obtain ⟨c',hs',hv',hout'⟩ := exists_kempeStep_singleton G e v (c v) (by rw [hv]; exact Ne.symm he) hc
  have hid : c' = c := by
    ext x : 1
    by_cases hx : x = v
    · subst x; exact hv'
    exact (hout' x hx).trans (hout x hx)
  subst c'
  exact ⟨e,.single hs,.single hs',hv,hout⟩

lemma clear_color {n k : ℕ} (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin k))
    (a : Fin k) (s : Finset (Fin n)) (same : ∀ x ∈ s, c x = a)
    (free : ∀ x ∈ s, ∃ b, b ≠ a ∧ ∀ z, G.Adj x z → c z ≠ b) :
    ∃ e : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c e ∧
      ReflTransGen (IsKempeChange G) e c ∧ (∀ x ∈ s, e x ≠ a) ∧
      ∀ x ∉ s, e x = c x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,.refl,.refl,by simp,fun _ _ => rfl⟩
  | @insert x s hn ih =>
    obtain ⟨e,hce,hec,clean,off⟩ := ih
      (fun y hy => same y (Finset.mem_insert_of_mem hy))
      (fun y hy => free y (Finset.mem_insert_of_mem hy))
    obtain ⟨b,hb,hb'⟩ := free x (Finset.mem_insert_self _ _)
    have hno : ∀ z, G.Adj x z → e z ≠ b := by
      intro z hz
      have hout : z ∉ s := fun hs => c.valid hz
        ((same x (Finset.mem_insert_self _ _)).trans (same z (Finset.mem_insert_of_mem hs)).symm)
      rw [off z hout]
      exact hb' z hz
    obtain ⟨f,hef,hfe,hfx,elsewhere⟩ := choose_spare G e x b hno
    refine ⟨f,hce.trans hef,hfe.trans hec,?_,?_⟩
    · intro y hy
      by_cases h : y = x
      · subst y; rwa [hfx]
      rw [elsewhere y h]
      exact clean y ((Finset.mem_insert.mp hy).resolve_left h)
    intro y hy
    simp only [Finset.mem_insert,not_or] at hy
    exact (elsewhere y hy.1).trans (off y hy.2)

theorem OMA.solution : OMA.R_arxiv_2502_10147_R1_H3_R1.H3 := by
  classical
  intro n k G c d t ht a ha
  by_cases h : ∃ y, G.Adj t y ∧ c y = a ∧ ∀ b, b ≠ a → ∃ z, G.Adj y z ∧ c z = b
  · exact Or.inl h
  right
  let s := Finset.univ.filter (fun y => G.Adj t y ∧ c y = a)
  have mem (y : Fin n) : y ∈ s ↔ G.Adj t y ∧ c y = a := by simp [s]
  have free : ∀ y ∈ s, ∃ b, b ≠ a ∧ ∀ z, G.Adj y z → c z ≠ b := by
    intro y hy
    have := (mem y).mp hy
    by_contra! hno
    exact h ⟨y,this.1,this.2,hno⟩
  obtain ⟨g,hcg,hgc,hclean,hoff⟩ := clear_color G c a s (fun y hy => ((mem y).mp hy).2) free
  have hn : ∀ y, G.Adj t y → g y ≠ a := by
    intro y hy
    by_cases hm : y ∈ s
    · exact hclean y hm
    rw [hoff y hm]
    exact fun eq => hm ((mem y).mpr ⟨hy,eq⟩)
  obtain ⟨e,hge,heg,he,oe⟩ := choose_spare G g t a hn
  obtain ⟨f,hdf,hfd,hf,of'⟩ := choose_spare G d t a ha
  refine ⟨e,f,hcg.trans hge,heg.trans hgc,hdf,hfd,?_,?_⟩
  · intro x hx
    by_cases hxt : x = t
    · subst x; exact False.elim (hx (he.trans hf.symm))
    intro heq
    have hout : x ∉ s := by
      intro hm
      obtain ⟨h₁,h₂⟩ := (mem x).mp hm
      exact ha x h₁ (heq.symm.trans h₂)
    exact hx ((oe x hxt).trans ((hoff x hout).trans (heq.trans (of' x hxt).symm)))
  exact fun sub => sub (show t ∈ {x | c x ≠ d x} from ht) (he.trans hf.symm)
