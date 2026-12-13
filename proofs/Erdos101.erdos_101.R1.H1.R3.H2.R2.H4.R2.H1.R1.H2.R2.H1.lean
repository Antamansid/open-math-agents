import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R2
import Mathlib
/-! Extract separated ordered blocks in a dense linear set system.
A marked edge is a set of four vertices meeting W. Two vertices
are together in at most one edge. The rank windows need not have
uniform metric width. -/
namespace OrderedBlocks
open Finset
open scoped Classical

variable {V E : Type} {S : Finset V} {A : Finset E}
  {F : E → Finset V} {f : V → ℝ} {M D : ℕ}

noncomputable def pos (S : Finset V) (f : V → ℝ) (x : V) :=
  (S.filter fun y => f y < f x).card

theorem earlier {x y : V} (hx : x ∈ S) (lt : f x < f y) :
    pos S f x < pos S f y := by
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,b.trans lt⟩
  · intro rev
    exact lt_irrefl _ (mem_filter.mp (rev (mem_filter.mpr ⟨hx,lt⟩))).2

theorem ranked (inj : ∀ x ∈ S, ∀ y ∈ S, f x=f y → x=y) :
    Set.InjOn (pos S f) (S : Set V) := by
  intro x hx y hy eq
  rcases lt_trichotomy (f x) (f y) with l|l|l
  · exact False.elim ((earlier hx l).ne eq)
  · exact inj x hx y hy l
  · exact False.elim ((earlier hy l).ne eq.symm)

def close (S : Finset V) (f : V → ℝ) (D : ℕ) (s : Finset V) :=
  ∃ x ∈ s, ∃ y ∈ s, pos S f x < pos S f y ∧ pos S f y < pos S f x + 2*D

theorem discard (inj : ∀ x ∈ S, ∀ y ∈ S, f x=f y → x=y)
    (sub : ∀ e ∈ A, F e ⊆ S)
    (lin : ∀ e ∈ A, ∀ g ∈ A, ∀ x y, x≠y →
      x ∈ F e → y ∈ F e → x ∈ F g → y ∈ F g → e=g) (D : ℕ) :
    (A.filter fun e => close S f D (F e)).card ≤ S.card*(2*D) := by
  let T := A.filter fun e => close S f D (F e)
  have pick (e : T) : ∃ x ∈ F e.val, ∃ y ∈ F e.val,
      pos S f x < pos S f y ∧ pos S f y < pos S f x+2*D :=
    (mem_filter.mp e.property).2
  choose x hx y hy ord using pick
  let code := fun e : T => (x e,pos S f (y e)-pos S f (x e))
  have mem (e : T) := (mem_filter.mp e.property).1
  have one : Function.Injective code := by
    intro e g eq
    have ex : x e=x g := congrArg Prod.fst eq
    have ey : pos S f (y e)-pos S f (x e)=pos S f (y g)-pos S f (x g) :=
      congrArg Prod.snd eq
    have sy : y e=y g := by
      apply ranked inj (sub _ (mem e) (hy e)) (sub _ (mem g) (hy g))
      rw [ex] at ey
      have := ord e
      have := ord g
      have v := (ord e).1
      rw [ex] at v
      omega
    apply Subtype.ext
    apply lin _ (mem e) _ (mem g) _ _ _ (hx e) (hy e)
    · rw [ex];exact hx g
    · rw [sy];exact hy g
    · exact fun h => (ord e).1.ne (congrArg (pos S f) h)
  have c : T.attach.card ≤ (S ×ˢ range (2*D)).card := by
    apply card_le_card_of_injOn code _ one.injOn
    intro e _
    exact mem_product.mpr ⟨sub _ (mem e) (hx e),mem_range.mpr
      (show pos S f (y e)-pos S f (x e)<2*D by have v := ord e;omega)⟩
  simpa only [card_attach,card_product,card_range] using c

noncomputable def block (S : Finset V) (f : V → ℝ) (D : ℕ) (x : V) :=
  pos S f x / D

theorem separate (d : 0 < D) {x y : V}
    (gt : pos S f x + 2*D ≤ pos S f y) :
    block S f D x+1 < block S f D y := by
  apply (Nat.le_div_iff_mul_le d).mpr
  change (pos S f x / D+1+1)*D ≤ pos S f y
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self (pos S f x) D
  omega

set_option maxHeartbeats 900000 in
theorem blocks {W : Finset V} (inj : ∀ x ∈ S, ∀ y ∈ S, f x=f y → x=y)
    (sub : ∀ e ∈ A, F e ⊆ S)
    (lin : ∀ e ∈ A, ∀ g ∈ A, ∀ x y, x≠y →
      x ∈ F e → y ∈ F e → x ∈ F g → y ∈ F g → e=g)
    (sz : ∀ e ∈ A, (F e).card=4)
    (mark : ∀ e ∈ A, ∃ p ∈ F e, p ∈ W)
    (d : 0 < D) (bound : S.card < M*D)
    (u : ℝ) (posu : 0 < u)
    (h : (S.card : ℝ)*(2*D) + (M:ℝ)^4*u < A.card) :
    ∃ B ⊆ A, u < (B.card : ℝ) ∧ ∃ J : Finset ℕ, J.card=4 ∧
      (∀ i ∈ J, ∀ j ∈ J, i<j → i+1<j) ∧ ∃ k ∈ J, ∀ e ∈ B,
      (F e).image (block S f D) = J ∧ ∃ x ∈ F e, x ∈ W ∧ block S f D x=k := by
  let T := A.filter fun e => ¬ close S f D (F e)
  let g := block S f D
  have ha {e} (m : e ∈ T) := (mem_filter.mp m).1
  have far {e} (m : e ∈ T) {x y} (hx : x ∈ F e) (hy : y ∈ F e)
      (lt : pos S f x < pos S f y) : g x+1<g y := by
    apply separate d
    exact le_of_not_gt (fun z => (mem_filter.mp m).2 ⟨x,hx,y,hy,lt,z⟩)
  have size {e} (m : e ∈ T) : ((F e).image g).card=4 := by
    rw [← sz e (ha m),card_image_iff]
    intro x hx y hy eq
    rcases lt_trichotomy (pos S f x) (pos S f y) with l|l|l
    · have := far m hx hy l;omega
    · exact ranked inj (sub e (ha m) hx) (sub e (ha m) hy) l
    · have := far m hy hx l;omega
  have small {e} (m : e ∈ T) : (F e).image g ⊆ range M := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul d).mpr
      (lt_of_le_of_lt (card_filter_le _ _) bound))
  have pick (e : E) : ∃ k : ℕ, e ∈ T → ∃ x ∈ F e, x ∈ W ∧ g x=k := by
    by_cases m : e ∈ T
    · obtain ⟨x,hx,hw⟩ := mark e (ha m)
      exact ⟨g x,fun _ => ⟨x,hx,hw,rfl⟩⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose b hb using pick
  have here {e} (m : e ∈ T) : b e ∈ (F e).image g := by
    obtain ⟨x,hx,_,v⟩ := hb e m
    exact mem_image.mpr ⟨x,hx,v⟩
  let code := fun e => (b e,((F e).image g).erase (b e))
  let C := range M ×ˢ (range M).powersetCard 3
  have hc : ∀ e ∈ T, code e ∈ C := by
    intro e m
    refine mem_product.mpr ⟨small m (here m),mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · exact (erase_subset _ _).trans (small m)
    · rw [card_erase_of_mem (here m),size m]
  have num : C.card ≤ M^4 := by
    unfold C
    rw [card_product,card_powersetCard,card_range,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  have mass : C.card • u < (T.card : ℝ) := by
    have loss := discard inj sub lin D
    have total := card_filter_add_card_filter_not (s:=A) (fun e => close S f D (F e))
    have l : (A.card : ℝ) ≤ (S.card : ℝ)*(2*D)+(T.card : ℝ) := by
      exact_mod_cast (show A.card ≤ S.card*(2*D)+T.card by unfold T;omega)
    rw [nsmul_eq_mul]
    have n : (C.card : ℝ) ≤ (M:ℝ)^4 := by exact_mod_cast num
    linarith [mul_le_mul_of_nonneg_right n posu.le]
  obtain ⟨⟨k,U⟩,_,big⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hc mass
  let B := T.filter fun e => code e=(k,U)
  have prop (e : E) (m : e ∈ B) :
      (F e).image g=insert k U ∧ ∃ x ∈ F e, x ∈ W ∧ g x=k := by
    obtain ⟨t,c⟩ := mem_filter.mp m
    have a : b e=k := congrArg Prod.fst c
    have v : ((F e).image g).erase (b e)=U := congrArg Prod.snd c
    rw [← a,← v,insert_erase (here t)]
    exact ⟨rfl,hb e t⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0<B.card by exact_mod_cast posu.trans big)
  have t := (mem_filter.mp he).1
  refine ⟨B,fun _ m => ha (mem_filter.mp m).1,big,insert k U,
    (prop e he).1 ▸ size t,?_,k,mem_insert_self _ _,prop⟩
  rw [← (prop e he).1]
  intro i hi j hj lt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact far t hx hy (lt_of_not_ge (fun rev => lt.not_ge (Nat.div_le_div_right rev)))

theorem scale {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, M ≤ n → (n : ℝ)*(2*(↑(n/M+1 : ℕ) : ℝ)) +
      (M:ℝ)^4*(δ*(n:ℝ)^2) < (η*n)*(η*n)/4 := by
  obtain ⟨M,gt⟩ := exists_nat_gt (32/η^2)
  have pm : 0 < (M:ℝ) := lt_trans (by positivity) gt
  have pm' : 0 < M := by exact_mod_cast pm
  refine ⟨M,pm',η^2/(16*(M:ℝ)^4),by positivity,?_⟩
  intro n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast pm'.trans_le hn
  have bd : (M : ℝ)*↑(n/M+1:ℕ) ≤ 2*(n:ℝ) := by
    exact_mod_cast (show M*(n/M+1) ≤ 2*n by
      rw [mul_add,mul_one]; have := Nat.mul_div_le n M;omega)
  have a : (32:ℝ)< M*η^2 := (div_lt_iff₀ (by positivity : 0 < η^2)).mp gt
  have y : (n:ℝ)*(2*↑(n/M+1:ℕ)) < η^2*(n:ℝ)^2/8 := by
    apply lt_of_mul_lt_mul_left _ pm.le
    linarith only [mul_le_mul_of_nonneg_right bd pn.le, mul_lt_mul_of_pos_right a (sq_pos_of_pos pn)]
  have z : (M:ℝ)^4 * (η^2/(16*(M:ℝ)^4) * n^2) = η^2 * (n:ℝ)^2 / 16 := by
    field_simp
  rw [z]
  linarith only [y,mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos pn)]

end OrderedBlocks

open EuclideanGeometry OrderedBlocks
open OMA.R_Erdos101_erdos_101_R1 (four_lines_finite four_points line_through)
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R2.H1 := by
  intro η hη
  obtain ⟨M,hm,δ,hδ,ineq⟩ := scale hη
  refine ⟨M,hm,δ,hδ,?_⟩
  intro S W hN hWS hWlarge hdeg t ht
  let n : ℝ := S.card
  let f (p : ℝ²) : ℝ := p 0 + t * p 1
  -- Incidence counting argument from the sibling rank reduction.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0d51f0973b51bc4ec92a083b858fb0e027aa792/reductions/Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H1.R1.H2.R1.lean#L55-L99 (via LTS Wiki)
  let A := (four_lines_finite S).toFinset.filter (fun L => ∃ p ∈ W, p ∈ L)
  have hrich {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1

  have hpencil (p : ℝ²) (hp : p ∈ W) :
      η * n ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    obtain ⟨C, hC, hCmem⟩ := hdeg p hp
    have hsub : C ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hpL, hLrich⟩ := hCmem L hL
      have hLA : L ∈ A := Finset.mem_filter.mpr
        ⟨(four_lines_finite S).mem_toFinset.mpr hLrich, ⟨p, hp, hpL⟩⟩
      exact Finset.mem_filter.mpr ⟨hLA, hpL⟩
    exact hC.trans (by exact_mod_cast Finset.card_le_card hsub)

  have hcount :
      (∑ L ∈ A, ((W.filter (fun p => p ∈ L)).card : ℝ)) =
      ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    have hnat : (∑ L ∈ A, (W.filter (fun p => p ∈ L)).card) =
        ∑ p ∈ W, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    exact_mod_cast hnat

  have hinc : (η * n) * (η * n) ≤ (A.card : ℝ) * 4 := by
    calc
      (η * n) * (η * n) ≤ (W.card : ℝ) * (η * n) :=
        mul_le_mul_of_nonneg_right hWlarge
          (mul_nonneg hη.le (Nat.cast_nonneg S.card))
      _ = ∑ _p ∈ W, η * n := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum hpencil
      _ = ∑ L ∈ A, ((W.filter (fun p => p ∈ L)).card : ℝ) := hcount.symm
      _ ≤ ∑ _L ∈ A, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro L hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ S.filter (fun p => p ∈ L) := by
          intro p hp
          obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩
        have hcard := Finset.card_le_card hsub
        rw [four_points (hrich hL)] at hcard
        exact_mod_cast hcard
      _ = (A.card : ℝ) * 4 := by simp [nsmul_eq_mul]


  let F := fun L : AffineSubspace ℝ ℝ² => S.filter fun p => p ∈ L
  have sub : ∀ L ∈ A, F L ⊆ S := fun _ _ => Finset.filter_subset _ _
  have unique : ∀ L ∈ A, ∀ G ∈ A, ∀ x y, x≠y →
      x ∈ F L → y ∈ F L → x ∈ F G → y ∈ F G → L=G := by
    intro L hl G hg x y ne a b c e
    exact (line_through (hrich hl) (Finset.mem_filter.mp a).2
      (Finset.mem_filter.mp b).2 ne).symm.trans
      (line_through (hrich hg) (Finset.mem_filter.mp c).2 (Finset.mem_filter.mp e).2 ne)
  have pick : ∀ L ∈ A, ∃ p ∈ F L, p ∈ W := by
    intro L hl
    obtain ⟨x,hx,xl⟩ := (Finset.mem_filter.mp hl).2
    exact ⟨x,Finset.mem_filter.mpr ⟨hWS hx,xl⟩,hx⟩
  have big := (ineq S.card hN).trans_le ((div_le_iff₀ (by norm_num : (0 : ℝ)<4)).mpr hinc)
  have pn : 0 < (S.card : ℝ) := by exact_mod_cast hm.trans_le hN
  obtain ⟨B,hB,hc,J,js,gaps,k,hk,b⟩ := blocks (f:=f) ht sub unique
    (fun _ hl => four_points (hrich hl)) pick (Nat.succ_pos _) (Nat.lt_mul_div_succ S.card hm)
    (δ*(S.card:ℝ)^2) (by positivity) big
  refine ⟨B,hc,J,js,gaps,k,hk,?_⟩
  intro L hl
  obtain ⟨eq,x,hx,hw,hk'⟩ := b L hl
  exact ⟨hrich (hB hl),eq,x,hw,(Finset.mem_filter.mp hx).2,hk'⟩

