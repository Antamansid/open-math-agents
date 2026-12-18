import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1

/-! Iterated rooted products for common-root two-color reachability. -/
namespace RootCopies
open Finset Relation
open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1

variable {V W : Type}

lemma project_walk {R : V → V → Prop} {S : W → W → Prop} {a b : V}
    (f : V → W) (step : ∀ x y, R x y → f x = f y ∨ S (f x) (f y))
    (p : ReflTransGen R a b) : ReflTransGen S (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | @tail x y _ h ih =>
    rcases step x y h with e|e
    · rwa [← e]
    · exact .tail ih e

lemma base_cap [Fintype V] (D : Digraph V) (u : V)
    (bad : ¬ ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C)
    (c : V → V → Bool) (S : Finset V)
    (h : ∀ x ∈ S, ReflTransGen (fun i j => D.Adj i j ∧ c i j = true) u x ∧
        ReflTransGen (fun i j => D.Adj i j ∧ c i j = false) x u) :
    S.card ≤ Fintype.card V - 1 := by
  by_contra! hlarge
  have he : S = univ := Finset.eq_univ_of_card S (by
    have := Finset.card_le_univ S
    omega)
  let A : Set (V × V) := {e | D.Adj e.1 e.2 ∧ c e.1 e.2 = true}
  let I : Set (V × V) := {e | D.Adj e.1 e.2 ∧ c e.1 e.2 = false}
  obtain ⟨B,hB,b⟩ := liftOut D u A (fun _ hx => hx.1) (fun x => (h x (by simp [he])).1)
  obtain ⟨C,hC,g⟩ := liftIn D u I (fun _ hx => hx.1) (fun x => (h x (by simp [he])).2)
  apply bad
  refine ⟨B,C,b,g,Set.disjoint_left.mpr ?_⟩
  intro e eb ec
  exact (by decide : true ≠ false) ((hB eb).2.symm.trans (hC ec).2)

def copies (D : Digraph V) (E : Digraph W) (r : W) : Digraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ E.Adj x.2 y.2) ∨ (x.2 = r ∧ y.2 = r ∧ D.Adj x.1 y.1)

theorem strong {k : ℕ} {D : Digraph V} {E : Digraph W} (r : W)
    (hd : IsArcStrong D k) (he : IsArcStrong E k) : IsArcStrong (copies D E r) k := by
  classical
  intro X hx x y
  let R := fun a b => (copies D E r).Adj a b ∧ (a,b) ∉ X
  change ReflTransGen R x y
  have vertical (a : V) (i j : W) : ReflTransGen R (a,i) (a,j) := by
    let F := X.image fun t => (t.1.2,t.2.2)
    have h := he F (Finset.card_image_le.trans_lt hx) i j
    apply project_walk (fun w => (a,w)) _ h
    intro m n e
    exact Or.inr ⟨Or.inl ⟨rfl,e.1⟩,fun ht => e.2 (Finset.mem_image.mpr ⟨_,ht,rfl⟩)⟩
  have horiz (a b : V) : ReflTransGen R (a,r) (b,r) := by
    let F := X.image fun t => (t.1.1,t.2.1)
    have h := hd F (Finset.card_image_le.trans_lt hx) a b
    apply project_walk (fun v => (v,r)) _ h
    intro m n e
    exact Or.inr ⟨Or.inr ⟨rfl,rfl,e.1⟩,fun ht => e.2 (Finset.mem_image.mpr ⟨_,ht,rfl⟩)⟩
  exact (vertical x.1 x.2 r).trans ((horiz x.1 y.1).trans (vertical y.1 r y.2))

lemma product_cap [Fintype V] (D : Digraph V) (E : Digraph W) (u : V) (r : W)
    (bad : ¬ ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C)
    (K : ℕ)
    (cap : ∀ (c : W → W → Bool) (S : Finset W),
      (∀ x ∈ S, ReflTransGen (fun i j => E.Adj i j ∧ c i j = true) r x ∧
        ReflTransGen (fun i j => E.Adj i j ∧ c i j = false) x r) → S.card ≤ K)
    (c : V × W → V × W → Bool) (S : Finset (V × W))
    (h : ∀ x ∈ S,
      ReflTransGen (fun i j => (copies D E r).Adj i j ∧ c i j = true) (u,r) x ∧
      ReflTransGen (fun i j => (copies D E r).Adj i j ∧ c i j = false) x (u,r)) :
    S.card ≤ (Fintype.card V - 1) * K := by
  classical
  let d := fun a b => c (a,r) (b,r)
  let R := fun b i j => (copies D E r).Adj i j ∧ c i j = b
  have level (b : Bool) (i j : V × W) (hh : R b i j) :
      i.1 = j.1 ∨ (D.Adj i.1 j.1 ∧ d i.1 j.1 = b) := by
    rcases hh with ⟨hij,hc⟩
    rcases hij with h1|⟨h1,h2,h3⟩
    · exact Or.inl h1.1
    exact Or.inr ⟨h3,by unfold d; rw [show (i.1,r) = i from Prod.ext rfl h1.symm,
      show (j.1,r) = j from Prod.ext rfl h2.symm]; exact hc⟩
  have hb : (S.image Prod.fst).card ≤ Fintype.card V - 1 := by
    apply base_cap D u bad d
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨project_walk Prod.fst (level true) (h z hz).1,
      project_walk Prod.fst (level false) (h z hz).2⟩
  have hf (a : V) : (S.filter fun z => z.1 = a).card ≤ K := by
    let f := fun z : V × W => if z.1 = a then z.2 else r
    let e := fun i j => c (a,i) (a,j)
    have inside (b : Bool) (i j : V × W) (hh : R b i j) :
        f i = f j ∨ (E.Adj (f i) (f j) ∧ e (f i) (f j) = b) := by
      rcases hh with ⟨hij,hc⟩
      rcases hij with ⟨ij,hij⟩|⟨hi,hj,_⟩
      · by_cases hi : i.1 = a
        · have hj := ij.symm.trans hi
          right
          simp only [f, hi,hj,if_true,e]
          exact ⟨hij,by rw [show (a,i.2) = i from Prod.ext hi.symm rfl, show (a,j.2) = j from Prod.ext hj.symm rfl]; exact hc⟩
        · have hj : j.1 ≠ a := fun e => hi (ij.trans e)
          left
          simp [f,hi,hj]
      · left
        simp [f,hi,hj]
    let F := S.filter fun z => z.1 = a
    have hc : (F.image Prod.snd).card = F.card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj he
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he
    change F.card ≤ K
    rw [← hc]
    apply cap e
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
    have h₁ := project_walk (S := fun i j => E.Adj i j ∧ e i j = true) f (inside true) (h i hs).1
    have h₂ := project_walk (S := fun i j => E.Adj i j ∧ e i j = false) f (inside false) (h i hs).2
    simpa [f,he] using And.intro h₁ h₂
  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo Prod.fst (S : Set (V × W))
    (S.image Prod.fst) from fun z hz => Finset.mem_image_of_mem _ hz)]
  exact le_trans (Finset.sum_le_sum (fun a _ => hf a))
    (by simpa using Nat.mul_le_mul_right K hb)

end RootCopies

theorem OMA.solution : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1.H1 := by
  intro k V inst D u hD bad t
  induction t with
  | zero =>
    let E : Digraph Unit := ⟨fun _ _ => False⟩
    refine ⟨Unit,inferInstance,E,(),by simp,?_,?_⟩
    · intro X _ x y
      rw [Subsingleton.elim x y]
    · intro _ S _
      simpa using Finset.card_le_univ S
  | succ t ih =>
    obtain ⟨W,instW,E,r,card,strong,cap⟩ := ih
    refine ⟨V × W, inferInstance, RootCopies.copies D E r,(u,r),?_,
      RootCopies.strong r hD strong,?_⟩
    · rw [Fintype.card_prod,card,pow_succ']
    · intro c S h
      rw [pow_succ']
      exact RootCopies.product_cap D E u r bad _ cap c S h
