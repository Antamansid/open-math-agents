import OMAReductions.R_Erdos64_erdos_64_R2_H2_R3
import Mathlib
/-! Quantitative interpolation between the cubic-density thresholds.
The small-component argument and component sums adapt the proofs of
CubicGirth.component_size, CubicCount.density_from_components and
CubicCount.eight_elevenths in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06e7df3de273bb1cc675bf54d3a96032ae46566c/reductions/Erdos64.erdos_64.R2.lean (via LTS Wiki)
-/
namespace TriangleBudget
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def marked (a : V) := ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
  G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

def paired (a : V) := ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
  G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
  (∀ z, G.Adj a z → G.degree z = 3 → z = b) ∧
  (∀ z, G.Adj b z → G.degree z = 3 → z = a)

theorem tiny
    (nbr : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (cut : ∀ C : Finset V, C.Nonempty → (∃ v, v ∉ C) →
      (∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card)
    (C : Finset V) (cc : C.Nonempty) (sm : C.card < 4)
    (cub : ∀ x ∈ C, G.degree x = 3)
    (closed : ∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C) :
    2 ≤ C.card ∧ ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ marked G a ∧ marked G b ∧
      (C.card ≤ 2 → paired G a ∧ paired G b) := by
  have proper : ∃ v, v ∉ C := by
    by_contra! h
    obtain ⟨x,hx⟩ := cc
    have := G.degree_lt_card_verts x
    have eq := cub x hx
    rw [eq_univ_iff_forall.mpr h,card_univ] at sm
    omega
  obtain ⟨v,hvC,hv,hcut⟩ := cut C cc proper closed
  let S := (G.neighborFinset v) ∩ C
  have two : 2 ≤ S.card := by dsimp [S];omega
  have clique (a b : V) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : G.Adj a b := by
    obtain ⟨hva,haC⟩ := mem_inter.mp ha
    obtain ⟨hvb,hbC⟩ := mem_inter.mp hb
    have va := (G.mem_neighborFinset ..).mp hva
    have vb := (G.mem_neighborFinset ..).mp hvb
    by_contra ab
    obtain ⟨u,au,hu⟩ := nbr a
    obtain ⟨w,bw,hw⟩ := nbr b
    have huC := closed haC au hu
    have hwC := closed hbC bw hw
    have aus : a ≠ u := au.ne
    have bws : b ≠ w := bw.ne
    have ubs : u ≠ b := fun e => ab (e ▸ au)
    have was : w ≠ a := fun e => ab (e ▸ bw.symm)
    have uw : u ≠ w := by
      rintro rfl
      have f := pair a b hab
      have g : 1 < ((G.neighborFinset a) ∩ G.neighborFinset b).card :=
        one_lt_card_iff.mpr ⟨v,u,by simp [va.symm,vb.symm],by simp [au,bw],fun h => hvC (h ▸ huC)⟩
      omega
    have sub : ({a,b,u,w} : Finset V) ⊆ C := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption
    have bound := card_le_card sub
    simp [hab,aus,was.symm,bws,ubs.symm,uw] at bound
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp two
  obtain ⟨hva,haC⟩ := mem_inter.mp ha
  obtain ⟨hvb,hbC⟩ := mem_inter.mp hb
  have va := (G.mem_neighborFinset ..).mp hva
  have vb := (G.mem_neighborFinset ..).mp hvb
  have ab := clique _ _ ha hb hab
  have upper : S.card ≤ 2 := by
    have sub : S ⊆ insert a ((G.neighborFinset v) ∩ G.neighborFinset a) := by
      intro y hy
      by_cases h : y = a
      · simp [h]
      exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1,
        (G.mem_neighborFinset _ _).mpr (clique _ _ ha hy (Ne.symm h))⟩)
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (pair _ _ va.ne) 1))
  have four : G.degree v = 4 := by change S.card ≥ _ at hcut; omega
  refine ⟨one_lt_card_iff.mpr ⟨a,b,haC,hbC,hab⟩,a,haC,b,hbC,hab,
    ⟨b,v,cub _ hbC,four,va,vb,ab⟩,⟨a,v,cub _ haC,four,vb,va,ab.symm⟩,?_⟩
  intro small
  have only (z : V) (hz : z ∈ C) : z=a ∨ z=b := by
    have eq : ({a,b} : Finset V) = C :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨haC,singleton_subset_iff.mpr hbC⟩) (by simpa [hab] using small)
    simpa [← eq] using hz
  have left (z) (e : G.Adj a z) (h : G.degree z=3) :=
    (only z (closed haC e h)).resolve_left e.ne.symm
  have right (z) (e : G.Adj b z) (h : G.degree z=3) :=
    (only z (closed hbC e h)).resolve_right e.ne.symm
  exact ⟨⟨b,v,cub _ hbC,four,va,vb,ab,left,right⟩,
    ⟨a,v,cub _ haC,four,vb,va,ab.symm,right,left⟩⟩

theorem weighted {W : Type*} [Fintype W] (Q : SimpleGraph W)
    [DecidableRel Q.Adj] (b i : W → ℕ)
    (tinyW : ∀ C : Q.ConnectedComponent, C.supp.ncard < 4 →
      2 ≤ C.supp.ncard ∧ ∃ x y : C, x ≠ y ∧
        b x = 1 ∧ b y = 1 ∧ (C.supp.ncard ≤ 2 → i x = 1 ∧ i y = 1)) :
    4 * Fintype.card W ≤ 3 * (∑ x, Q.degree x) + ∑ x, i x ∧
    6 * Fintype.card W ≤ 4 * (∑ x, Q.degree x) + (∑ x, b x) + ∑ x, i x := by
  classical
  have byComponent (f : W → ℕ) :
      (∑ C : Q.ConnectedComponent, ∑ x : C, f x) = ∑ x : W, f x := by
    rw [← Fintype.sum_sigma' (fun (C : Q.ConnectedComponent) (x : C) => f x)]
    let e : (Σ C : Q.ConnectedComponent, C) ≃ W := Equiv.sigmaFiberEquiv Q.connectedComponentMk
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have localBound (C : Q.ConnectedComponent) :
      4 * Fintype.card C ≤ 3 * (∑ x : C, Q.degree x) + ∑ x : C, i x ∧
      6 * Fintype.card C ≤ 4 * (∑ x : C, Q.degree x) + (∑ x : C, b x) + ∑ x : C, i x := by
    have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← C.toSimpleGraph.edgeFinset_card] at hconn
    have hdeg := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have preserve (x : C) : C.toSimpleGraph.degree x = Q.degree x := by
      convert! Q.degree_induce_of_neighborSet_subset (v := (⟨x, x.property⟩ : C.supp))
        (fun y hy => C.mem_supp_of_adj_mem_supp x.property hy) using 1
      congr 1
      exact Subsingleton.elim _ _
    simp only [preserve] at hdeg
    by_cases large : 4 ≤ Fintype.card C
    · omega
    have card : C.supp.ncard = Fintype.card C := by rw [← Nat.card_eq_fintype_card];rfl
    obtain ⟨le,x,y,ne,bx,by',pair⟩ := tinyW C (by omega)
    have lower (f : W → ℕ) (fx : f x = 1) (fy : f y = 1) : 2 ≤ ∑ z : C, f z := by
      have g := sum_le_sum_of_subset (f:=fun z : C => f z)
        (subset_univ ({x,y} : Finset C))
      simpa [ne,fx,fy] using g
    have ib := lower b bx by'
    by_cases two : C.supp.ncard ≤ 2
    · have ii := lower i (pair two).1 (pair two).2
      omega
    omega
  have cards : (∑ C : Q.ConnectedComponent, Fintype.card C) = Fintype.card W := by
    simpa using byComponent (fun _ => 1)
  have p := Finset.sum_le_sum (s := Finset.univ) fun C _ => (localBound C).1
  have q := Finset.sum_le_sum (s := Finset.univ) fun C _ => (localBound C).2
  simp only [sum_add_distrib,← Finset.mul_sum,cards,byComponent (fun x => Q.degree x),
    byComponent b,byComponent i] at p q
  exact ⟨p,q⟩

set_option maxHeartbeats 1800000 in
theorem constraints
    (hmin : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (cut : ∀ C : Finset V, C.Nonempty → (∃ v, v ∉ C) →
      (∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card)
    : let L := univ.filter (fun x => G.degree x = 3)
      let E := ∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), (G.degree x - 4)
      let B := (L.filter (marked G)).card
      let I := (L.filter (paired G)).card
      I ≤ B ∧ B ≤ L.card ∧
      12 * Fintype.card V + 3*E ≤ 17 * L.card + I ∧
      16 * Fintype.card V + 4*E ≤ 22 * L.card + B + I := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let _ : Fintype (↑L : Set V) := inferInstanceAs (Fintype ↥L)
  let H := univ.filter fun x => G.degree x ≠ 3
  let Q := G.induce (L : Set V)
  let inside (x : V) := (G.neighborFinset x).filter (· ∈ L)
  let cross (x : V) := (G.neighborFinset x).filter (· ∈ H)
  have hdeg (v : L) : Q.degree v = (inside v).card := by
    have he := congrArg Finset.card (G.map_neighborFinset_induce (s := (L : Set V)) v)
    simp [Q, inside, Finset.filter_mem_eq_inter] at he ⊢
    convert! he using 1
    congr 1
    exact Subsingleton.elim _ _
  let b (x : V) := if marked G x then 1 else 0
  let i (x : V) := if paired G x then 1 else 0
  have dataQ : ∀ K : Q.ConnectedComponent, K.supp.ncard < 4 →
      2 ≤ K.supp.ncard ∧ ∃ x y : K, x ≠ y ∧
        b x.val.val = 1 ∧ b y.val.val = 1 ∧
        (K.supp.ncard ≤ 2 → i x.val.val = 1 ∧ i y.val.val = 1) := by
    intro K sm
    let C : Finset V := K.supp.toFinset.map (.subtype (· ∈ L))
    have mem (x : V) : x ∈ C ↔ ∃ h : x ∈ L, (⟨x,h⟩ : L) ∈ K.supp := by
      simp [C,Finset.mem_map]
    have size : C.card = K.supp.ncard := by
      simp only [C,card_map,Set.toFinset_card,Set.fintypeCard_eq_ncard]
    have cc : C.Nonempty := by
      obtain ⟨x,hx⟩ := K.nonempty_supp
      exact ⟨x.val,(mem _).mpr ⟨x.property,hx⟩⟩
    have cub : ∀ x ∈ C, G.degree x = 3 :=
      fun x hx => (mem_filter.mp ((mem x).mp hx).choose).2
    have closed : ∀ ⦃x y⦄, x ∈ C → G.Adj x y → G.degree y = 3 → y ∈ C := by
      intro x y hx ha hy
      obtain ⟨hxl,hxk⟩ := (mem _).mp hx
      have hyl : y ∈ L := mem_filter.mpr ⟨mem_univ _,hy⟩
      have localEdge : Q.Adj (⟨x,hxl⟩ : L) ⟨y,hyl⟩ := ha
      exact (mem _).mpr ⟨hyl, (K.mem_supp_congr_adj localEdge).mp hxk⟩
    obtain ⟨le,x,hx,y,hy,ne,mx,my,pr⟩ := tiny G nbr pair cut C cc (by omega) cub closed
    obtain ⟨xl,xk⟩ := (mem _).mp hx
    obtain ⟨yl,yk⟩ := (mem _).mp hy
    refine ⟨by omega,⟨⟨x,xl⟩,xk⟩,⟨⟨y,yl⟩,yk⟩,fun e => ne (congrArg (fun z : K => z.val.val) e),
      by simp [b,mx],by simp [b,my],?_⟩
    intro h
    obtain ⟨ix,iy⟩ := pr (by omega)
    simp [i,ix,iy]
  have hw := weighted Q (fun x => b x.val) (fun x => i x.val) dataQ
  change (4 * Fintype.card ↥L ≤ 3 * (∑ x : L, Q.degree x) + ∑ x : L, i x.val) ∧
      (6 * Fintype.card ↥L ≤ 4 * (∑ x : L, Q.degree x) + (∑ x : L, b x.val) + ∑ x : L, i x.val) at hw
  simp only [Fintype.card_coe,hdeg,L.sum_coe_sort (fun x => (inside x).card),
    L.sum_coe_sort b,L.sum_coe_sort i] at hw
  have sb : (∑ x ∈ L, b x) = (L.filter (marked G)).card := by
    unfold b
    rw [Finset.sum_boole]
    rfl
  have si : (∑ x ∈ L, i x) = (L.filter (paired G)).card := by
    unfold i
    rw [Finset.sum_boole]
    rfl
  rw [sb,si] at hw
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, (cross y).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hn : G.degree x ≠ 3 := (mem_filter.mp hx).2
        have same : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hn,h⟩⟩
        rw [Finset.sum_boole, same, G.card_neighborFinset_eq_degree]
        rfl
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        have same : H.filter (fun x => G.Adj x y) = cross y := by
          ext x
          simp [cross,G.adj_comm,and_comm]
        rw [Finset.sum_boole, same]
        rfl
  have excess : 4 * H.card + (∑ x ∈ H, (G.degree x - 4)) = ∑ x ∈ H, G.degree x := by
    rw [show 4*H.card = ∑ _x ∈ H, 4 by simp [mul_comm],← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have := hmin.trans (G.minDegree_le_degree x)
    have hh := (mem_filter.mp hx).2
    omega
  have total : (∑ y ∈ L, (inside y).card) + (∑ y ∈ L, (cross y).card) = 3*L.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _y ∈ L, 3 := by
        refine sum_congr rfl fun y hy => ?_
        have hd : G.degree y = 3 := (mem_filter.mp hy).2
        simpa only [L, H, inside, cross, mem_filter, mem_univ, true_and,
          G.card_neighborFinset_eq_degree, hd] using
          (G.neighborFinset y).card_filter_add_card_filter_not (fun z => G.degree z = 3)
      _ = _ := by simp [mul_comm]
  have parts := (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  change L.card + H.card = (univ : Finset V).card at parts
  rw [card_univ] at parts
  have sub : L.filter (paired G) ⊆ L.filter (marked G) := by
    intro x hx
    obtain ⟨xl,y,v,hy,hv,va,vb,xy,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xl,y,v,hy,hv,va,vb,xy⟩
  refine ⟨card_le_card sub,card_le_card (filter_subset _ _),?_⟩
  change 12 * Fintype.card V + 3*(∑ x ∈ H, (G.degree x - 4)) ≤ 17 * L.card + (L.filter (paired G)).card ∧
    16 * Fintype.card V + 4*(∑ x ∈ H, (G.degree x - 4)) ≤ 22 * L.card +
      (L.filter (marked G)).card + (L.filter (paired G)).card
  omega

end TriangleBudget

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R3.H1 := by
  intro n G dec low edge nbr pair cut
  have t := TriangleBudget.constraints G low edge nbr pair cut
  rw [Fintype.card_fin] at t
  dsimp only at t ⊢
  convert! t using 1 <;> congr! 15

