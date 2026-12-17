import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2

/-! Initial color intervals on a partition into cliques.
Compare the clique argument in the parent reduction. Here the
partition is specified by a label map with no enumeration or
separate size formula for its fibres.

Use four labels for the horizontal and vertical arms. Rotate
colors on the longer arms. Assign each of the four corner cells
to a row or column so the colors on each label form an initial
interval. When both vertical arms have length one they may also
form a single horizontal pair. The exchange case trades one
corner color with the final color of the second vertical arm.
If both pairs of arms are equal use a symmetric layout.
The only remaining small cases have at most three rows and
three columns, and take a cyclic coloring. -/

namespace FourLines
open SimpleGraph

theorem packed {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring ℕ) (tag : V → ℕ)
    (hc : ∀ x y, tag x = tag y → x ≠ y → G.Adj x y)
    (hp : ∀ x i, i < C x → ∃ y, tag y = tag x ∧ C y = i) : G.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let L : Set V := {x | C x < k}
  have he : L = ⋃ i : Fin k, C.colorClass i.val := by
    ext x
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨C x,h⟩,rfl⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      change C x = i.val at hi
      change C x < k
      rw [hi]
      exact i.isLt
  have hs : L.ncard = ∑ i < k, (C.colorClass i).ncard := by
    rw [he,Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j h
      exact Set.disjoint_left.mpr fun x hx hy => h (Fin.ext (hx.symm.trans hy))),
      finsum_eq_sum_of_fintype,Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  rw [← hs]
  unfold SimpleGraph.indepNumK
  apply le_antisymm
  · apply le_csSup
    · refine ⟨Fintype.card V,?_⟩
      rintro n ⟨f,_,rfl⟩
      simpa using Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i))
    · exact ⟨_,fun i : Fin k => C.isIndepSet_colorClass i.val,congrArg Set.ncard he.symm⟩
  apply csSup_le
  · exact ⟨0,fun _ => ∅,by simp⟩
  rintro n ⟨f,hf,rfl⟩
  let R := Set.range tag
  let part (r : R) : Set V := {x | tag x = r.val}
  have splitAll (S : Set V) : S.ncard = ∑ r : R, (S ∩ part r).ncard := by
    have hu : S = ⋃ r : R, S ∩ part r := by
      ext x
      exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨_,x,rfl⟩,h,rfl⟩,
        fun h => (Set.mem_iUnion.mp h).choose_spec.1⟩
    calc
      _ = (⋃ r : R, S ∩ part r).ncard := congrArg Set.ncard hu
      _ = _ := by
        rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
          intro r s h
          refine Set.disjoint_left.mpr fun x hx hy => h (Subtype.ext ?_)
          exact Eq.trans (Eq.symm hx.2) hy.2),finsum_eq_sum_of_fintype]
  rw [splitAll,splitAll L]
  apply Finset.sum_le_sum
  intro r _
  by_cases hs : part r ⊆ L
  · exact Set.ncard_le_ncard (fun x hx => ⟨hs hx.2,hx.2⟩)
  obtain ⟨x,hx,hxl⟩ := Set.not_subset.mp hs
  have hl : k ≤ C x := le_of_not_gt hxl
  have hb : k ≤ (L ∩ part r).ncard := by
    have hsub : Set.Iio k ⊆ C '' (L ∩ part r) := by
      intro i hi
      obtain ⟨y,hy,hy'⟩ := hp x i (lt_of_lt_of_le hi hl)
      exact ⟨y,⟨show C y < k by rwa [hy'],hy.trans hx⟩,hy'⟩
    have h := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans Set.ncard_image_le
    simpa using h
  apply le_trans _ hb
  rw [Set.iUnion_inter]
  calc
    _ ≤ ∑ i : Fin k, (f i ∩ part r).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _i : Fin k, 1 := by
      refine Finset.sum_le_sum fun i _ => Set.ncard_le_one_iff_subsingleton.mpr ?_
      rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩
      by_contra hne
      exact hf i hu hv hne (hc u v (Eq.trans hu' (Eq.symm hv')) hne)
    _ = k := by simp

abbrev Layout := ℕ × ℕ × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

-- The first coordinate is the label of the second vertical arm,
-- the second its last color. Each corner has a label and a color.
def present (a b c d : ℕ) (P : Layout) (l z : ℕ) : Prop :=
  (l=0 ∧ z<a) ∨ (l=1 ∧ z<b) ∨ (l=2 ∧ z<c) ∨
  (l=P.1 ∧ (z+1<d ∨ (0<d ∧ z=P.2.1))) ∨
  (l,z)=P.2.2.1 ∨ (l,z)=P.2.2.2.1 ∨ (l,z)=P.2.2.2.2.1 ∨ (l,z)=P.2.2.2.2.2

def fit (a b c d : ℕ) (P : Layout) : Prop :=
  let (t,h,(l,u),(m,v),(r,w),(s,z)) := P
  (t=3 ∨ (t=2 ∧ c=1 ∧ d=1 ∧ h=1 ∧ l=0 ∧ m=0 ∧ r=1 ∧ s=1)) ∧
  (l=0 ∨ l=2) ∧ (m=0 ∨ m=3) ∧ (r=1 ∨ r=2) ∧ (s=1 ∨ s=3) ∧
  (h+1 ≥ d ∧ (d=1 → h+1 ≠ c)) ∧
  (a ≤ u ∧ a ≤ v ∧ b ≤ w ∧ b ≤ z) ∧
  (c ≤ u ∧ c ≤ w ∧ d ≤ v+1 ∧ d ≤ z+1 ∧ (0<d → v≠h ∧ z≠h)) ∧
  (u ≠ v ∧ w ≠ z ∧ u ≠ w ∧ v ≠ z) ∧
  (∀ i < u, present a b c d P l i) ∧
  (∀ i < v, present a b c d P m i) ∧
  (∀ i < w, present a b c d P r i) ∧
  (∀ i < z, present a b c d P s i) ∧
  (0 < d → ∀ i < h, present a b c d P t i)

def board (a b c d x y : ℕ) : Prop :=
  (x=0 ∧ y<a+2) ∨ (x=1 ∧ y<b+2) ∨ (y=0 ∧ x<c+2) ∨ (y=1 ∧ x<d+2)

def tile (a b c d : ℕ) (P : Layout) (x y l z : ℕ) : Prop :=
  (x=0 ∧ 2≤y ∧ y<a+2 ∧ l=0 ∧ ((y=2 ∧ z+1=a) ∨ z+3=y)) ∨
  (x=1 ∧ 2≤y ∧ y<b+2 ∧ l=1 ∧ z+2=y) ∨
  (y=0 ∧ 2≤x ∧ x<c+2 ∧ l=2 ∧ ((x=2 ∧ z+1=c) ∨ z+3=x)) ∨
  (y=1 ∧ 2≤x ∧ x<d+2 ∧ l=P.1 ∧ ((x=d+1 ∧ z=P.2.1) ∨ (x<d+1 ∧ z+2=x))) ∨
  (x=0 ∧ y=0 ∧ (l,z)=P.2.2.1) ∨
  (x=0 ∧ y=1 ∧ (l,z)=P.2.2.2.1) ∨
  (x=1 ∧ y=0 ∧ (l,z)=P.2.2.2.2.1) ∨
  (x=1 ∧ y=1 ∧ (l,z)=P.2.2.2.2.2)

variable {a b c d x y x' y' l z l' z' : ℕ} {P : Layout}

lemma fill (h : present a b c d P l z) :
    ∃ x y, board a b c d x y ∧ tile a b c d P x y l z := by
  rcases h with ⟨hl,hz⟩|⟨hl,hz⟩|⟨hl,hz⟩|⟨hl,hz⟩|h|h|h|h
  · by_cases he : z+1=a
    · exact ⟨0,2,by unfold board;omega,Or.inl (by omega)⟩
    exact ⟨0,z+3,by unfold board;omega,Or.inl (by omega)⟩
  · exact ⟨1,z+2,by unfold board;omega,Or.inr (Or.inl (by omega))⟩
  · by_cases he : z+1=c
    · exact ⟨2,0,by unfold board;omega,Or.inr (Or.inr (Or.inl (by omega)))⟩
    exact ⟨z+3,0,by unfold board;omega,Or.inr (Or.inr (Or.inl (by omega)))⟩
  · rcases hz with h|h
    · exact ⟨z+2,1,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
    exact ⟨d+1,1,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  · exact ⟨0,0,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,h⟩))))⟩
  · exact ⟨0,1,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,h⟩)))))⟩
  · exact ⟨1,0,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,h⟩))))))⟩
  · exact ⟨1,1,by unfold board;omega,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,h⟩)))))))⟩

lemma assigned (h : board a b c d x y) : ∃ l z, tile a b c d P x y l z := by
  by_cases hx : x<2
  · by_cases hy : y<2
    · interval_cases x <;> interval_cases y
      · exact ⟨P.2.2.1.1,P.2.2.1.2,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))⟩
      · exact ⟨P.2.2.2.1.1,P.2.2.2.1.2,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))))⟩
      · exact ⟨P.2.2.2.2.1.1,P.2.2.2.2.1.2,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))))⟩
      · exact ⟨P.2.2.2.2.2.1,P.2.2.2.2.2.2,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))))⟩
    unfold board at h
    by_cases h0 : x=0
    · exact ⟨0,if y=2 then a-1 else y-3,Or.inl (by split <;> omega)⟩
    exact ⟨1,y-2,Or.inr (Or.inl (by omega))⟩
  unfold board at h
  by_cases h0 : y=0
  · exact ⟨2,if x=2 then c-1 else x-3,Or.inr (Or.inr (Or.inl (by split <;> omega)))⟩
  exact ⟨P.1,if x=d+1 then P.2.1 else x-2,
    Or.inr (Or.inr (Or.inr (Or.inl (by split <;> omega))))⟩

set_option maxHeartbeats 2400000 in
lemma aligned (hab : b < a ∨ a ≠ 1) (hcd : d ≤ c) (hf : fit a b c d P)
    (h : tile a b c d P x y l z) (h' : tile a b c d P x' y' l' z') :
    (l=l' → x=x' ∨ y=y') ∧
    ((x=x' ∨ y=y') → z=z' → x=x' ∧ y=y' ∧ l=l') := by
  obtain ⟨t,h0,⟨l₁,u⟩,⟨l₂,v⟩,⟨l₃,w⟩,⟨l₄,e⟩⟩ := P
  obtain ⟨ht,hl,hm,hr,hs,hh,hu,hv,hd,_⟩ := hf
  simp only [tile,Prod.mk.injEq] at h h'
  rcases h with h|h|h|h|h|h|h|h <;> rcases h' with g|g|g|g|g|g|g|g <;>
    grind only

lemma earlier (hf : fit a b c d P) (h : tile a b c d P x y l z) {i : ℕ} (hi : i<z) :
    present a b c d P l i := by
  obtain ⟨t,h0,⟨l₁,u⟩,⟨l₂,v⟩,⟨l₃,w⟩,⟨l₄,e⟩⟩ := P
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,hv,hw,he,hd⟩ := hf
  simp only [tile,Prod.mk.injEq] at h
  rcases h with h|h|h|h|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · rcases h with ⟨_,_,_,rfl,(⟨_,rfl⟩|h)⟩
    · exact hd (by omega) i hi
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,Or.inl (by omega)⟩)))
  · exact hu _ hi
  · exact hv _ hi
  · exact hw _ hi
  · exact he _ hi

private lemma highRows (hab : b<a) (hcd : d<c) (h : c ≤ b) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(0,a),(0,a+1),(1,b),(1,b+1)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma above (hab : b<a) (hcd : d<c) (h : c<a ∧ b<c ∧ d≤b) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(0,a),(0,a+1),(2,c),(1,b)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma below (hab : b<a) (hcd : d<c) (h : a≤c ∧ d≤b) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(2,c+1),(0,a),(2,c),(1,b)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma highCols (hab : b<a) (hcd : d<c) (h : a≤d) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(2,c),(3,d),(2,c+1),(3,d+1)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma stagger (_hab : b<a) (hcd : d<c) (h : c≤a ∧ b<d) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(0,a+1),(0,a),(2,c),(3,d)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma mirror (_hab : b<a) (hcd : d<c) (h : a<c ∧ b<d ∧ d<a) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(2,c),(0,a),(2,c+1),(3,d)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma joint (hab : b<a) (hcd : d=c) (h : 1≤b ∧ c=1) :
    ∃ P, fit a b c d P := by
  refine ⟨(2,1,(0,a),(0,a+1),(1,b),(1,b+1)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma short (hab : b<a) (hcd : d=c) (h : b=0 ∧ c=1 ∧ a=1) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,2,(2,2),(3,1),(2,1),(3,0)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma sameRows (hab : b<a) (hcd : d=c) (h : 2≤c ∧ c≤b) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(0,a),(0,a+1),(1,b),(1,b+1)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma sameCols (hab : b<a) (hcd : d=c) (h : 2≤c ∧ a≤c) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,d-1,(2,c),(3,c+1),(2,c+1),(3,c)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

private lemma exchange (_hab : b<a) (hcd : d=c) (h : b<c ∧ c<a) :
    ∃ P, fit a b c d P := by
  refine ⟨(3,c,(0,a+1),(0,a),(2,c),(3,c-1)),?_⟩
  simp only [fit,present,Prod.mk.injEq]
  grind (splits := 24) only

theorem choose_fit (hab : b<a) (hcd : d≤c) : ∃ P, fit a b c d P := by
  by_cases hc : c=0
  · have hd : d=0 := by omega
    subst c d
    refine ⟨(3,0,(0,a),(0,a+1),(1,b),(1,b+1)),?_⟩
    simp only [fit,present,Prod.mk.injEq]
    grind (splits := 24) only
  rcases (show d=c ∨ d<c by omega) with h|h
  · have cases : (1≤b ∧ c=1) ∨ (b=0 ∧ c=1 ∧ a=1) ∨ (2≤c ∧ c≤b) ∨
        (2≤c ∧ a≤c) ∨ (b<c ∧ c<a) := by omega
    exact cases.elim (joint hab h) fun h₁ => h₁.elim (short hab h) fun h₂ =>
      h₂.elim (sameRows hab h) fun h₃ => h₃.elim (sameCols hab h) (exchange hab h)
  · have cases : c≤b ∨ (c<a ∧ b<c ∧ d≤b) ∨ (a≤c ∧ d≤b) ∨
        a≤d ∨ (c≤a ∧ b<d) ∨ (a<c ∧ b<d ∧ d<a) := by omega
    exact cases.elim (highRows hab h) fun h₁ => h₁.elim (above hab h) fun h₂ =>
      h₂.elim (below hab h) fun h₃ => h₃.elim (highCols hab h) fun h₄ =>
        h₄.elim (stagger hab h) (mirror hab h)

lemma unique (h : tile a b c d P x y l z) (h' : tile a b c d P x y l' z') :
    l=l' ∧ z=z' := by
  unfold tile at h h'
  grind (splits := 24) only

section General

variable {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : V → ℕ)
    (inj : ∀ x y, X x = X y → Y x = Y y → x=y)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (X x = X y ∨ Y x = Y y))

include inj hadj

theorem board_coloring (hm : ∀ x, board a b c d (X x) (Y x))
    (huv : ∀ u v, board a b c d u v → ∃ y, X y=u ∧ Y y=v)
    (hab : b<a ∨ a≠1) (hcd : d≤c) (hp : ∃ P, fit a b c d P) : G.CDSColorable := by
  obtain ⟨P,hP⟩ := hp
  have ht (x : V) : ∃ l z, tile a b c d P (X x) (Y x) l z := assigned (hm x)
  choose L Z h using ht
  let C : G.Coloring ℕ := SimpleGraph.Coloring.mk Z (by
    intro x y he hz
    obtain ⟨hne,hxy⟩ := (hadj x y).mp he
    obtain ⟨hi,hj,_⟩ := (aligned hab hcd hP (h x) (h y)).2 hxy hz
    exact hne (inj _ _ hi hj))
  apply packed _ C L
  · intro x y he hne
    exact (hadj x y).mpr ⟨hne,(aligned hab hcd hP (h x) (h y)).1 he⟩
  · intro x i hi
    obtain ⟨u,v,hu,htile⟩ := fill (earlier hP (h x) hi)
    obtain ⟨y,rfl,rfl⟩ := huv u v hu
    exact ⟨y,unique (h y) htile⟩

lemma symmetric (hm : ∀ x, board a a c c (X x) (Y x))
    (huv : ∀ u v, board a a c c u v → ∃ y, X y=u ∧ Y y=v)
    (hca : c ≤ a) : G.CDSColorable := by
  by_cases ha : a=1
  · subst a
    let C : G.Coloring ℕ := SimpleGraph.Coloring.mk (fun v => (X v+Y v+1)%3) (by
      intro x y he hz
      have hx := hm x
      have hy := hm y
      unfold board at hx hy
      obtain ⟨hne,hxy⟩ := (hadj _ _).mp he
      exact hne (inj x y (by omega) (by omega)))
    apply packed _ C X
    · exact fun x y he hn => (hadj x y).mpr ⟨hn,Or.inl he⟩
    intro x i hi
    change i < (X x + Y x + 1)%3 at hi
    have hx := hm x
    unfold board at hx
    let v := (i+5-X x)%3
    have hv : board 1 1 c c (X x) v := by
      unfold board v
      omega
    obtain ⟨y,he,hv'⟩ := huv _ _ hv
    refine ⟨y,he,?_⟩
    change (X y + Y y + 1)%3 = i
    rw [he,hv']
    unfold v
    omega
  apply board_coloring G X Y inj hadj hm huv (Or.inr ha) le_rfl
  by_cases hc : c=1
  · refine ⟨(2,1,(0,a),(0,a+1),(1,a+1),(1,a)),?_⟩
    simp only [fit,present,Prod.mk.injEq]
    grind (splits := 24) only
  · refine ⟨(3,c-1,(0,a),(0,a+1),(1,a+1),(1,a)),?_⟩
    simp only [fit,present,Prod.mk.injEq]
    grind (splits := 24) only

lemma orient (hm : ∀ x, board a b c d (X x) (Y x))
    (huv : ∀ u v, board a b c d u v → ∃ y, X y=u ∧ Y y=v)
    (hab : b≤a) (hcd : d≤c) : G.CDSColorable := by
  have hi : ∀ x y, Y x=Y y → X x=X y → x=y := fun x y hy hx => inj x y hx hy
  have hj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (Y x=Y y ∨ X x=X y) :=
    fun x y => by rw [hadj,or_comm]
  have ht (u v : ℕ) : board a b c d u v ↔ board c d a b v u := by unfold board; tauto
  have hv (u v : ℕ) (h : board c d a b u v) : ∃ y, Y y=u ∧ X y=v := by
    obtain ⟨y,hx,hy⟩ := huv v u ((ht v u).mpr h)
    exact ⟨y,hy,hx⟩
  have hs (x : V) := (ht _ _).mp (hm x)
  by_cases hr : b<a
  · exact board_coloring G X Y inj hadj hm huv (Or.inl hr) hcd (choose_fit hr hcd)
  by_cases hc : d<c
  · exact board_coloring G Y X hi hj hs hv (Or.inl hc) hab (choose_fit hc hab)
  have he : b=a := by omega
  have hf : d=c := by omega
  subst b d
  rcases le_total c a with h|h
  · exact symmetric G X Y inj hadj hm huv h
  · exact symmetric G Y X hi hj hs hv h

end General

/-- Every Young diagram with Durfee square of side exactly two is CDS-colorable. -/
theorem durfee_two (μ : YoungDiagram) (hs : (1,1) ∈ μ)
    (hw : μ.rowLen 2 ≤ 2) : μ.toSimpleGraph.CDSColorable := by
  have hr1 : 1 < μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp hs
  have hc1 : 1 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp hs
  have hc := μ.colLen_anti 0 1 (by decide)
  have hr := μ.rowLen_anti 0 1 (by decide)
  have hm : ∀ x y, (x,y) ∈ μ ↔
      board (μ.rowLen 0-2) (μ.rowLen 1-2) (μ.colLen 0-2) (μ.colLen 1-2) x y := by
    intro x y
    unfold board
    constructor
    · intro he
      have hu : y < μ.rowLen x := YoungDiagram.mem_iff_lt_rowLen.mp he
      have hv : x < μ.colLen y := YoungDiagram.mem_iff_lt_colLen.mp he
      by_cases hx : x<2
      · interval_cases x <;> omega
      have := μ.rowLen_anti 2 x (by omega)
      have hy : y<2 := by omega
      interval_cases y <;> omega
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hadj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  exact orient μ.toSimpleGraph (fun x => x.val.1) (fun x => x.val.2)
    (fun _ _ h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)) hadj
    (fun x => (hm _ _).mp x.property)
    (fun u v h => ⟨⟨(u,v),(hm u v).mpr h⟩,rfl,rfl⟩) (by omega) (by omega)

end FourLines

theorem OMA.solution :
    OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2.H1 := by
  intro μ hs _ _ _ _ hw
  exact FourLines.durfee_two μ hs hw
