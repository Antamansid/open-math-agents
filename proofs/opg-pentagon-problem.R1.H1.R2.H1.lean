import OMAReductions.R_opg_pentagon_problem_R1_H1_R2
import Mathlib
/-! An implication criterion on monochromatic endpoints. -/
namespace PentagonCut
open Relation Finset SimpleGraph
open scoped Classical

variable {W : Type}

def flip (u : W × Bool) : W × Bool := (u.1,!u.2)

theorem inv (u : W × Bool) : flip (flip u) = u := by simp [flip]

theorem assign [Fintype W] (R : W × Bool → W × Bool → Prop)
    (rev : ∀ x y, R x y → R (flip y) (flip x))
    (ok : ∀ x, ¬ (ReflTransGen R x (flip x) ∧ ReflTransGen R (flip x) x)) :
    ∃ on : W × Bool → Prop, (∀ x, on (flip x) ↔ ¬ on x) ∧
      ∀ x y, R x y → on x → on y := by
  let S (x : W × Bool) := univ.filter (ReflTransGen R x)
  let code := Fintype.equivFin (Finset (W × Bool))
  let N := Fintype.card (Finset (W × Bool))
  let r (x : W × Bool) := (S x).card * N + (code (S x)).val
  have ne (x : W × Bool) : r x ≠ r (flip x) := by
    intro eq
    have same : S x=S (flip x) := by
      have e (v : W × Bool) : r v % N = (code (S v)).val := by
        unfold r
        rw [Nat.add_comm,Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (code _).isLt
      exact code.injective (Fin.ext (by rw [← e,← e,eq]))
    have m (v : W × Bool) : v ∈ S v := mem_filter.mpr ⟨mem_univ _,.refl⟩
    exact ok x ⟨(mem_filter.mp (same.symm ▸ m (flip x) : flip x ∈ S x)).2,
      (mem_filter.mp (same ▸ m x : x ∈ S (flip x))).2⟩
  have mono (x y : W × Bool) (edge : R x y) : r y ≤ r x := by
    have sub : S y ⊆ S x := fun v hv =>
      mem_filter.mpr ⟨mem_univ _,ReflTransGen.head edge (mem_filter.mp hv).2⟩
    by_cases eq : S y=S x
    · unfold r; rw [eq]
    have lt := card_lt_card (show S y ⊂ S x from ⟨sub,fun h => eq (Subset.antisymm sub h)⟩)
    have h := Nat.mul_le_mul_right N lt
    rw [Nat.succ_mul] at h
    have u : (code (S y)).val < N := (code _).isLt
    unfold r
    omega
  refine ⟨fun x => r x < r (flip x),?_,?_⟩
  · intro x
    dsimp only
    rw [inv]
    have := ne x
    omega
  · intro x y e h
    exact lt_of_le_of_lt (mono x y e) (h.trans_le (mono _ _ (rev x y e)))

def chain (R : W × Bool → W × Bool → Prop) (n : ℕ) (f : ℕ → W × Bool) :=
  ∀ i < n, R (f i) (f (i+1))

theorem trace {R : W × Bool → W × Bool → Prop} {x y : W × Bool}
    (h : ReflTransGen R x y) :
    ∃ n f, chain R n f ∧ f 0=x ∧ f n=y := by
  induction h with
  | refl => exact ⟨0,fun _ => x,by simp [chain]⟩
  | @tail a b h e ih =>
    obtain ⟨n,f,c,u,v⟩ := ih
    let g (i : ℕ) := if i ≤ n then f i else b
    refine ⟨n+1,g,?_,by simp [g,u],by simp [g]⟩
    intro i hi
    by_cases z : i=n
    · subst i; simpa [g,v] using e
    simpa [g,show i ≤ n by omega,show i+1 ≤ n by omega] using c i (by omega)

theorem shortest [Fintype W] (R : W × Bool → W × Bool → Prop)
    (reach : ∃ x, ReflTransGen R x (flip x)) :
    ∃ n f, chain R n f ∧ f n=flip (f 0) ∧ n ≤ Fintype.card W := by
  obtain ⟨x,h⟩ := reach
  obtain ⟨m,g,c,u,v⟩ := trace h
  let P (n : ℕ) := ∃ f, chain R n f ∧ f n=flip (f 0)
  have ex : ∃ n, P n := ⟨m,g,c,by rw [u,v]⟩
  let n := Nat.find ex
  obtain ⟨f,path,ends⟩ : P n := Nat.find_spec ex
  have inj (i j : ℕ) (lt : i < j) (hj : j < n) (eq : (f i).1=(f j).1) : False := by
    by_cases same : f i=f j
    · let q (l : ℕ) := if l ≤ i then f l else f (l+(j-i))
      have left (l : ℕ) (h : l ≤ i) : q l=f l := if_pos h
      have right (l : ℕ) (h : i ≤ l) : q l=f (l+(j-i)) := by
        by_cases z : l=i
        · subst l; rw [left _ le_rfl,Nat.add_sub_of_le lt.le,same]
        exact if_neg (by omega)
      have small : P (n-(j-i)) := by
        refine ⟨q,?_,?_⟩
        · intro l hl
          by_cases b : l < i
          · rw [left l b.le,left _ b]; exact path _ (by omega)
          rw [right l (by omega),right _ (by omega),show l+1+(j-i)=l+(j-i)+1 by omega]
          exact path _ (by omega)
        rw [right _ (by omega),left 0 (by omega),Nat.sub_add_cancel (by omega),ends]
      have : n ≤ n-(j-i) := Nat.find_min' ex small
      omega
    have comp : f j=flip (f i) := by
      refine Prod.ext eq.symm ?_
      have ne : (f i).2 ≠ (f j).2 := fun h => same (Prod.ext eq h)
      simp only [flip]
      cases a : (f i).2 <;> cases b : (f j).2 <;> simp_all
    have small : P (j-i) := by
      refine ⟨fun l => f (i+l),?_,?_⟩
      · intro l hl
        exact path (i+l) (by omega)
      simpa only [Nat.add_sub_of_le lt.le,add_zero] using comp
    have : n ≤ j-i := Nat.find_min' ex small
    omega
  refine ⟨n,f,path,ends,?_⟩
  have mono : Set.InjOn (fun i => (f i).1) ↑(range n) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|l|l
    · exact (inj i j l (mem_range.mp hj) eq).elim
    · exact l
    exact (inj j i l (mem_range.mp hi) eq.symm).elim
  have cap := card_le_univ ((range n).image (fun i => (f i).1))
  rwa [card_image_of_injOn mono,card_range] at cap
-- Credit: @i-qedaudit (the transversal and odd walk lemmas).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/opg-pentagon-problem.R1.H1.R1.lean#L20-L107 (via LTS Wiki)
private theorem of_transversal {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hN : G.IsIndepSet (({v | ∃ w ∈ S, G.Adj w v} : Set V)))
    (hB : (G.induce Sᶜ).Colorable 2) : Nonempty (G →g (cycleGraph 5)) := by
  classical
  let middle (c : Fin 2) (edge : Bool) : Fin 5 :=
    if c = 0 then (if edge then 1 else 3) else (if edge then 4 else 2)
  have zero_middle : ∀ c : Fin 2, (cycleGraph 5).Adj 0 (middle c true) := by decide
  have middle_adj : ∀ c d : Fin 2, ∀ b t : Bool, c ≠ d →
      ¬ (b = true ∧ t = true) → (cycleGraph 5).Adj (middle c b) (middle d t) := by decide
  obtain ⟨f⟩ := hB
  let paint := fun v : V =>
    if h : v ∈ S then (0 : Fin 5)
    else middle (f ⟨v,h⟩) (decide (v ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V)))
  refine ⟨⟨paint, ?_⟩⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact (G.isIndepSet_iff.mp hS hx hy hxy.ne hxy).elim
    · have hyN : y ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V) := ⟨x,hx,hxy⟩
      simpa only [paint, dif_pos hx, dif_neg hy, decide_eq_true hyN] using
        zero_middle (f ⟨y,hy⟩)
  · by_cases hy : y ∈ S
    · have hxN : x ∈ ({v | ∃ w ∈ S, G.Adj w v} : Set V) := ⟨y,hy,hxy.symm⟩
      simpa only [paint, dif_neg hx, dif_pos hy, decide_eq_true hxN] using
        (zero_middle (f ⟨x,hx⟩)).symm
    · simp only [paint, dif_neg hx, dif_neg hy]
      apply middle_adj
      · exact f.valid (show (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
      · simp only [decide_eq_true_eq]
        rintro ⟨hxN,hyN⟩
        exact G.isIndepSet_iff.mp hN hxN hyN hxy.ne hxy

private theorem cut_repeat {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : Odd p.length) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hspan : j - i < p.length) (he : p.getVert i = p.getVert j) :
    ∃ u : V, ∃ q : G.Walk u u, Odd q.length ∧ q.length < p.length := by
  have hend : ((p.drop i).getVert (j - i)) = p.getVert i := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le, he]
  let a : G.Walk (p.getVert i) (p.getVert i) :=
    ((p.drop i).take (j - i)).copy rfl hend
  let b : G.Walk v v := (p.take i).append ((p.drop j).copy he.symm rfl)
  have ha : a.length = j - i := by
    simp only [a, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hb : b.length = i + (p.length - j) := by
    simp only [b, Walk.length_append, Walk.take_length, Walk.length_copy,
      Walk.drop_length]
    omega
  rcases hp with ⟨k,hk⟩
  by_cases h : Odd a.length
  · exact ⟨_, a, h, by omega⟩
  · refine ⟨_, b, ?_, by omega⟩
    rw [Nat.odd_iff] at h ⊢
    omega

private theorem odd_cycle_of_odd_walk {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : Odd p.length) :
    ∃ u : V, ∃ q : G.Walk u u, q.IsCycle ∧ Odd q.length ∧ q.length ≤ p.length := by
  classical
  let P := fun n : ℕ => ∃ u : V, ∃ q : G.Walk u u, Odd q.length ∧ q.length = n
  have existsP : ∃ n, P n := ⟨_, v, p, hp, rfl⟩
  obtain ⟨u,q,hq,hn⟩ := Nat.find_spec existsP
  have hmin (w : V) (r : G.Walk w w) (hr : Odd r.length) : q.length ≤ r.length := by
    rw [hn]
    exact Nat.find_min' existsP ⟨w,r,hr,rfl⟩
  have hne : q.length ≠ 1 := fun h => (q.adj_of_length_eq_one h).ne rfl
  have hthree : 3 ≤ q.length := by obtain ⟨k,hk⟩ := hq; omega
  have unique {i j : ℕ} (hi : 0 < i) (hj : j ≤ q.length) (hij : i < j)
      (hh : q.getVert i = q.getVert j) : False := by
    obtain ⟨w,r,hr,hlt⟩ := cut_repeat q hq hij hj (by omega) hh
    exact (hmin w r hr).not_gt hlt
  refine ⟨u,q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,hthree⟩, hq,
    hmin v p hp⟩
  apply (Walk.IsPath.getVert_injOn_iff _).mp
  intro i hi j hj hh
  change i ≤ q.tail.length at hi
  change j ≤ q.tail.length at hj
  rw [Walk.length_tail] at hi hj
  simp only [Walk.getVert_tail] at hh
  rcases lt_trichotomy i j with h | h | h
  · exact (unique (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) hh).elim
  · exact h
  · exact (unique (i := j + 1) (j := i + 1) (by omega) (by omega) (by omega) hh.symm).elim

private theorem egirth_le_of_odd_walk {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : Odd p.length) : G.egirth ≤ p.length := by
  obtain ⟨_,q,hc,_,hlen⟩ := odd_cycle_of_odd_walk p hp
  exact (SimpleGraph.egirth_le_length hc).trans (by exact_mod_cast hlen)


variable {V : Type} (G : SimpleGraph V) (c : V → Fin 2) (T : Set V)

def arrow (x y : T × Bool) : Prop :=
  y.2 = !x.2 ∧
  (if x.2 then (∃ a b, G.Adj x.1.val a ∧ G.Adj a b ∧ G.Adj b y.1.val)
   else G.Adj x.1.val y.1.val ∧ c x.1.val = c y.1.val)

theorem reverse_arrow (x y : T × Bool) (e : arrow G c T x y) :
    arrow G c T (flip y) (flip x) := by
  obtain ⟨eq,h⟩ := e
  unfold arrow
  simp only [flip,eq,Bool.not_not,true_and]
  split at h
  · rename_i u
    obtain ⟨a,b,r,s,t⟩ := h
    rw [if_pos u]
    exact ⟨b,a,t.symm,s.symm,r.symm⟩
  · rename_i u
    rw [if_neg u]
    exact ⟨h.1.symm,h.2.symm⟩

theorem color [Fintype T]
    (errors : ∀ x y, G.Adj x y → c x=c y → x ∈ T ∧ y ∈ T)
    (ok : ∀ x, ¬ (ReflTransGen (arrow G c T) x (flip x) ∧
      ReflTransGen (arrow G c T) (flip x) x)) :
    Nonempty (G →g cycleGraph 5) := by
  obtain ⟨on,opposite,move⟩ := assign _ (reverse_arrow G c T) ok
  let S : Set V := {v | ∃ h : v ∈ T, on (⟨v,h⟩,true)}
  have sep {x y : V} (hx : x ∈ S) (hy : y ∈ S) (a b : V)
      (u : G.Adj x a) (v : G.Adj a b) (w : G.Adj b y) : False := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    let l : T × Bool := (⟨x,i⟩,true)
    let r : T × Bool := (⟨y,j⟩,true)
    have h : arrow G c T l (flip r) := ⟨rfl,by exact ⟨a,b,u,v,w⟩⟩
    exact (opposite r).mp (move _ _ h hi) hj
  apply of_transversal (S := S)
  · apply G.isIndepSet_iff.mpr
    exact fun x hx y hy _ e => sep hx hy y x e e.symm e
  · apply G.isIndepSet_iff.mpr
    rintro a ⟨x,hx,u⟩ b ⟨y,hy,v⟩ _ e
    exact sep hx hy a b u e v.symm
  · refine ⟨Coloring.mk (fun v => c v.val) ?_⟩
    intro x y he eq
    obtain ⟨i,j⟩ := errors x.val y.val he eq
    let l : T × Bool := (⟨x.val,i⟩,true)
    let r : T × Bool := (⟨y.val,j⟩,true)
    have e : arrow G c T (flip l) r := ⟨rfl,by exact ⟨he,eq⟩⟩
    have nl : ¬ on l := fun h => x.property ⟨i,h⟩
    exact y.property ⟨j,move _ _ e ((opposite l).mpr nl)⟩

theorem expand (n : ℕ) (f : ℕ → T × Bool) (h : chain (arrow G c T) n f) :
    ∃ p : G.Walk (f 0).1.val (f n).1.val,
      p.length + (f n).2.toNat = 2*n + (f 0).2.toNat := by
  induction n with
  | zero => exact ⟨.nil,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨eq,e⟩ := h n (Nat.lt_succ_self _)
    split at e
    · rename_i t
      obtain ⟨a,b,u,v,w⟩ := e
      refine ⟨p.append (.cons u (.cons v (.cons w .nil))),?_⟩
      simp only [Walk.length_append,Walk.length_cons,Walk.length_nil,eq,t,
        Bool.not_true,Bool.toNat_false,Bool.toNat_true] at hp ⊢
      omega
    · rename_i t
      have z := Bool.eq_false_iff.mpr t
      refine ⟨p.append (.cons e.1 .nil),?_⟩
      simp only [Walk.length_append,Walk.length_cons,Walk.length_nil,eq,z,
        Bool.not_false,Bool.toNat_false,Bool.toNat_true] at hp ⊢
      omega

theorem obstruction [Fintype T] (bad : ∃ x, ReflTransGen (arrow G c T) x (flip x)) :
    G.egirth ≤ ((2 * Fintype.card T + 1 : ℕ) : ℕ∞) := by
  obtain ⟨n,f,h,ends,len⟩ := shortest _ bad
  obtain ⟨p,hp⟩ := expand G c T n f h
  have same : (f n).1.val = (f 0).1.val := by rw [ends]; rfl
  let v : G.Walk (f 0).1.val (f 0).1.val := p.copy rfl same
  have e : v.length = p.length := Walk.length_copy _ _ _
  have parity : Odd v.length ∧ v.length ≤ 2*Fintype.card T+1 := by
    rw [e,Nat.odd_iff]
    have eq : (f n).2= !(f 0).2 := by rw [ends]; rfl
    rw [eq] at hp
    cases t : (f 0).2 <;> simp [t] at hp <;> omega
  exact (egirth_le_of_odd_walk v parity.1).trans (by exact_mod_cast parity.2)

theorem fail [Fintype V] (no : ¬ Nonempty (G →g cycleGraph 5)) :
    let U := {v : V | ∃ w, G.Adj v w ∧ c v = c w}
    G.egirth ≤ ((2*U.ncard+1 : ℕ) : ℕ∞) ∧
    ∃ x, ReflTransGen (arrow G c U) x (flip x) ∧ ReflTransGen (arrow G c U) (flip x) x := by
  intro U
  have bad : ∃ x, ReflTransGen (arrow G c U) x (flip x) ∧
      ReflTransGen (arrow G c U) (flip x) x := by
    by_contra! h
    apply no
    apply color G c U
    · exact fun a b adj eq => ⟨⟨b,adj,eq⟩,⟨a,adj.symm,eq.symm⟩⟩
    · exact fun x h' => h x h'.1 h'.2
  obtain ⟨x,u,v⟩ := bad
  exact ⟨by simpa only [Set.fintypeCard_eq_ncard] using obstruction G c U ⟨x,u⟩,x,u,v⟩

end PentagonCut

theorem OMA.solution : OMA.R_opg_pentagon_problem_R1_H1_R2.H1 := by
  intro V _ G c
  exact PentagonCut.fail G c

