import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2_H1_R2
import Mathlib

/-! A representative triangle from every edge-connected component.
Merging the triangles through one covered edge costs at most its
multiplicity minus one. This gives a sharp bound without a cap on
the multiplicity. Compare the deletion argument in PR 255425. -/
namespace TriangleMerge
open SimpleGraph Finset Erdos600 Filter
open scoped Classical Topology


theorem collapse {α β : Type} [DecidableEq α] (T : Finset α) (E : Finset β) (L : β → Finset α)
    (link : ∀ e ∈ E, L e ⊆ T) (live : ∀ e ∈ E, (L e).Nonempty) :
    ∃ f : α → α, (∀ t ∈ T, f t ∈ T ∧ f (f t) = f t) ∧
      (∀ e ∈ E, ∀ t ∈ L e, ∀ u ∈ L e, f t = f u) ∧
      T.card + E.card ≤ (T.image f).card + ∑ e ∈ E, (L e).card := by
  induction E using Finset.induction_on with
  | empty => exact ⟨id,by simp⟩
  | @insert e E ne ih =>
    obtain ⟨f,closed,same,pay⟩ := ih
      (fun a h => link a (mem_insert_of_mem h))
      (fun a h => live a (mem_insert_of_mem h))
    obtain ⟨t,ht⟩ := live e (mem_insert_self _ _)
    have sub := link e (mem_insert_self _ _)
    let S := (L e).image f
    let g (x : α) := if f x ∈ S then f t else f x
    have mt : f t ∈ S := mem_image_of_mem _ ht
    have tc := closed t (sub ht)
    have gt : g (f t) = f t := by simp [g,tc.2,mt]
    have unchanged (x : α) (hx : x ∈ T) (no : f x ∉ S) : g (f x) = f x := by
      simp only [g,(closed x hx).2,if_neg no]
    refine ⟨g,?_,?_,?_⟩
    · intro x hx
      by_cases h : f x ∈ S
      · rw [show g x=f t by exact if_pos h]
        exact ⟨tc.1,gt⟩
      rw [show g x=f x by exact if_neg h]
      exact ⟨(closed x hx).1,unchanged x hx h⟩
    · intro a ha x hx y hy
      rcases mem_insert.mp ha with rfl|m
      · have mx : f x ∈ S := mem_image_of_mem _ hx
        have my : f y ∈ S := mem_image_of_mem _ hy
        simp only [g,if_pos mx,if_pos my]
      simp only [g,same a m x hx y hy]
    · have incl : T.image f ⊆ T.image g ∪ S.erase (f t) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        by_cases h : f x ∈ S
        · by_cases eq : f x = f t
          · exact mem_union_left _ (mem_image.mpr ⟨_,tc.1,gt.trans eq.symm⟩)
          exact mem_union_right _ (mem_erase.mpr ⟨eq,h⟩)
        exact mem_union_left _ (mem_image.mpr ⟨x,hx,if_neg h⟩)
      have cap := (card_le_card incl).trans (card_union_le _ _)
      have le : S.card ≤ (L e).card := card_image_le
      have := card_pos.mpr (show S.Nonempty from ⟨_,mt⟩)
      rw [card_erase_of_mem mt] at cap
      rw [sum_insert ne,card_insert_of_notMem ne]
      omega

variable {V : Type} [Fintype V]

noncomputable def covered (G : SimpleGraph V) :=
  G.edgeFinset.filter (fun e => (G.trianglesContaining e).Nonempty)

theorem side_count (G : SimpleGraph V) (t : Finset V) (ht : t ∈ G.cliqueFinset 3) :
    ((covered G).filter (fun e => e.toFinset ⊆ t)).card = 3 := by
  let S := (covered G).filter (fun e => e.toFinset ⊆ t)
  have clique := mem_cliqueFinset_iff.mp ht
  have inj : Set.InjOn (fun e : Sym2 V => e.toFinset) ↑S := by
    intro e _ f _ eq
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset]
    change e.toFinset=f.toFinset at eq
    rw [eq]
  have eq : S.image (fun e => e.toFinset) = t.powersetCard 2 := by
    ext u
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨m,s⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨s,Sym2.card_toFinset_of_not_isDiag _
        (G.not_isDiag_of_mem_edgeFinset (mem_filter.mp m).1)⟩
    intro h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    have inside : s(x,y).toFinset ⊆ t := by rwa [Sym2.toFinset_mk_eq]
    have edge := clique.isClique (sub (by simp : x ∈ ({x,y} : Finset V)))
      (sub (by simp : y ∈ ({x,y} : Finset V))) ne
    refine mem_image.mpr ⟨s(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,inside⟩,
      Sym2.toFinset_mk_eq⟩
    · exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr edge)
    · exact ⟨t,mem_filter.mpr ⟨ht,inside⟩⟩
  change S.card=3
  rw [← card_image_of_injOn inj,eq,card_powersetCard,clique.card_eq]
  decide

theorem double_count (G : SimpleGraph V) :
    (∑ e ∈ covered G, (G.trianglesContaining e).card) = 3*(G.cliqueFinset 3).card := by
  simp only [trianglesContaining,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  calc
    _ = ∑ _t ∈ G.cliqueFinset 3, 3 := sum_congr rfl fun t ht => side_count G t ht
    _ = _ := by simp [mul_comm]

theorem covered_eq (G : SimpleGraph V)
    (cov : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty) :
    covered G = G.edgeFinset := filter_true_of_mem cov

set_option maxHeartbeats 1300000 in
theorem extract (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ e ∈ H.edgeFinset, (H.trianglesContaining e).card = 1) ∧
      3*(covered G).card ≤ H.edgeFinset.card + 6*(G.cliqueFinset 3).card := by
  let T := G.cliqueFinset 3
  obtain ⟨f,closed,same,pay⟩ := collapse T (covered G) G.trianglesContaining
    (fun e _ => filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  let A := T.image f
  have fix (t : Finset V) (m : t ∈ A) : t ∈ T ∧ f t = t := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact closed x hx
  let E := G.edgeFinset.filter fun e => ∃ t ∈ A, e.toFinset ⊆ t
  obtain ⟨H,eqH⟩ : ∃ H : SimpleGraph V, H=fromEdgeSet (↑E : Set (Sym2 V)) := ⟨_,rfl⟩
  have edge (e : Sym2 V) : e ∈ H.edgeFinset ↔ e ∈ E := by
    rw [mem_edgeFinset,eqH,edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeFinset (mem_filter.mp h).1⟩⟩
  have sub : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro e he
    exact mem_edgeFinset.mp (mem_filter.mp ((edge e).mp (mem_edgeFinset.mpr he))).1
  have inc (t : Finset V) (x y : V) (hx : x ∈ t) (hy : y ∈ t) :
      s(x,y).toFinset ⊆ t := by
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  have keep : A ⊆ H.cliqueFinset 3 := by
    intro t ht
    have old := mem_cliqueFinset_iff.mp (fix t ht).1
    refine mem_cliqueFinset_iff.mpr ⟨?_,old.card_eq⟩
    intro x hx y hy ne
    apply H.mem_edgeSet.mp
    exact mem_edgeFinset.mp ((edge _).mpr (mem_filter.mpr
      ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr (old.isClique hx hy ne)),t,ht,inc t x y hx hy⟩))
  have fixed (u : Finset V) (m : u ∈ H.cliqueFinset 3) : f u = u := by
    have cl := mem_cliqueFinset_iff.mp m
    have ug : u ∈ T := mem_cliqueFinset_iff.mpr (cl.mono sub)
    have fc := mem_cliqueFinset_iff.mp (closed u ug).1
    symm
    apply eq_of_subset_of_card_le _ (by rw [fc.card_eq,cl.card_eq])
    intro x hx
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (by rw [cl.card_eq]; decide) x
    have xy := inc u x y hx hy
    have hu : u ∈ G.trianglesContaining s(x,y) := mem_filter.mpr ⟨ug,xy⟩
    have eh : s(x,y) ∈ H.edgeFinset :=
      mem_edgeFinset.mpr (H.mem_edgeSet.mpr (cl.isClique hx hy ne.symm))
    obtain ⟨eg,t,ht,st⟩ := mem_filter.mp ((edge _).mp eh)
    have dg : s(x,y) ∈ covered G := mem_filter.mpr ⟨eg,u,hu⟩
    rw [same _ dg _ hu t (mem_filter.mpr ⟨(fix t ht).1,st⟩),(fix t ht).2]
    exact st (by simp [Sym2.toFinset_mk_eq])
  have one (e : Sym2 V) (he : e ∈ H.edgeFinset) : (H.trianglesContaining e).card = 1 := by
    obtain ⟨eg,t,ht,st⟩ := mem_filter.mp ((edge e).mp he)
    have gt : t ∈ G.trianglesContaining e := mem_filter.mpr ⟨(fix t ht).1,st⟩
    refine card_eq_one.mpr ⟨t,?_⟩
    ext u
    rw [mem_singleton]
    constructor
    · intro hu
      obtain ⟨m,us⟩ : u ∈ H.cliqueFinset 3 ∧ e.toFinset ⊆ u := mem_filter.mp hu
      have gu : u ∈ G.trianglesContaining e := mem_filter.mpr
        ⟨mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp m).mono sub),us⟩
      exact (fixed u m).symm.trans ((same e (mem_filter.mpr ⟨eg,t,gt⟩) u gu t gt).trans
        (fix t ht).2)
    · rintro rfl
      exact mem_filter.mpr ⟨keep ht,st⟩
  refine ⟨H,sub,one,?_⟩
  have count := double_count H
  rw [covered_eq H (fun e he => card_pos.mp (by rw [one e he]; decide)),
    sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at count
  rw [double_count] at pay
  have k : (T.image f).card ≤ (H.cliqueFinset 3).card := card_le_card keep
  have joint := pay.trans (Nat.add_le_add_right k _)
  unfold T at joint
  omega

theorem capped (G : SimpleGraph V)
    (cov : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty)
    (cap : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card ≤ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ e ∈ H.edgeFinset, (H.trianglesContaining e).card = 1) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card +
        2*(G.edgeFinset.filter (fun e => 2 ≤ (G.trianglesContaining e).card)).card := by
  obtain ⟨H,h,one,loss⟩ := extract G
  refine ⟨H,h,one,?_⟩
  have count := double_count G
  rw [covered_eq G cov] at count loss
  have eq : (∑ e ∈ G.edgeFinset, (G.trianglesContaining e).card) =
      ∑ e ∈ G.edgeFinset, (1 + if 2 ≤ (G.trianglesContaining e).card then 1 else 0) := by
    apply sum_congr rfl
    intro e he
    have := cap e he
    have := card_pos.mpr (cov e he)
    split <;> omega
  rw [eq,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at count
  omega

end TriangleMerge

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_ii_R2_H1_R2.H1 := by
  intro n G
  have inst := Subsingleton.elim (instDecidableEqFin n)
    (fun a b => Classical.propDecidable (a=b))
  rw [inst]
  exact TriangleMerge.extract G

