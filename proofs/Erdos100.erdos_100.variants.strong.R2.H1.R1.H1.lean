import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2_H1_R1
import Mathlib

/-! A unit pair constrains the configuration to two perpendicular axes.
Pinning at the opposite extremities contracts the counts on the four rays. -/

namespace UnitAxes
open scoped EuclideanGeometry
open Finset Metric Erdos100
noncomputable section

abbrev Pt := ℝ²
def X (u v p : Pt) : ℝ :=
  (p 0-u 0)*(v 0-u 0)+(p 1-u 1)*(v 1-u 1)-1/2
def Y (u v p : Pt) : ℝ :=
  (p 1-u 1)*(v 0-u 0)-(p 0-u 0)*(v 1-u 1)

lemma coord (p q : Pt) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq]

lemma metric_eq {u v : Pt} (h : dist u v=1) (p q : Pt) :
    dist p q ^ 2 = (X u v p-X u v q)^2 + (Y u v p-Y u v q)^2 := by
  have he := coord v u
  rw [dist_comm,h,one_pow] at he
  rw [coord]
  unfold X Y
  linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*he

lemma horizontal {u v : Pt} (h : dist u v=1) :
    X u v u = -1/2 ∧ X u v v=1/2 ∧ Y u v u=0 ∧ Y u v v=0 := by
  have he := coord v u
  rw [dist_comm,h,one_pow] at he
  unfold X Y
  constructor
  · ring
  exact ⟨by linarith, by ring, by ring⟩

lemma on_axes {A : Finset Pt} {u v : Pt} (hu : u ∈ A) (hv : v ∈ A)
    (hh : dist u v = 1) (hs : DistancesSeparated A) (p : Pt) (hp : p ∈ A) :
    X u v p = 0 ∨ Y u v p = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := horizontal hh
  have e := metric_eq hh p u
  have f := metric_eq hh p v
  rw [ha,hc] at e
  rw [hb,hd] at f
  by_cases he : dist p u = dist p v
  · left; rw [he] at e; linarith
  right
  have h : |dist p u-dist p v|=1 :=
    le_antisymm (by rw [dist_comm p u,dist_comm p v]; exact (abs_dist_sub_le u v p).trans hh.le) (hs _ _ _ _ hp hu hp hv he)
  have heq : (dist p u-dist p v)^2=1 := by rw [← sq_abs,h];norm_num
  have eq : 2*X u v p = (dist p u-dist p v)*(dist p u+dist p v) := by linarith
  have ee := congrArg (fun x : ℝ => x^2) eq
  rw [mul_pow (dist p u-dist p v),heq] at ee
  nlinarith

lemma packed (S : Finset Pt) (f : Pt → ℝ) (lo hi : ℝ)
    (hu : ∀ x∈S, lo ≤ f x ∧ f x ≤ hi)
    (hs : ∀ x∈S, ∀ y∈S, x≠y → 1 ≤ |f x-f y|) (h : S.Nonempty) :
    (S.card:ℝ) ≤ hi-lo+1 := by
  classical
  induction S using Finset.strongInductionOn generalizing hi with
  | _ S ih =>
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image f h
    have hc := card_erase_add_one hx
    by_cases hn : (S.erase x).Nonempty
    · have hsmall (y : Pt) (hy : y ∈ S.erase x) : lo ≤ f y ∧ f y ≤ f x-1 := by
        obtain ⟨hn',hy'⟩ := mem_erase.mp hy
        have hg := hs x hx y hy' hn'.symm
        rw [abs_of_nonneg (sub_nonneg.mpr (hmax y hy'))] at hg
        exact ⟨(hu y hy').1,by linarith⟩
      have hh := ih _ (erase_ssubset hx) _ hsmall
        (fun _ hy _ hz => hs _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz)) hn
      rw [← hc,Nat.cast_add,Nat.cast_one]
      linarith [(hu x hx).2]
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_add] at hc
      rw [← hc,Nat.cast_one]
      linarith [(hu x hx).1,(hu x hx).2]

lemma ray (A S : Finset Pt) (f : Pt → ℝ) (p : Pt) (Y X R : ℝ)
    (hs : DistancesSeparated A) (hpp : p∈A) (hsub : S ⊆ A)
    (hh : ∀ x∈S, 0 ≤ f x ∧ f x ≤ X ∧ dist x p ^ 2 = f x ^ 2 + Y^2)
    (hi : ∀ x∈S, ∀ y∈S, f x=f y → x=y)
    (hy : 0<Y) (hr : 0<R) (he : R^2=X^2+Y^2) :
    ∃ B : ℝ, (B=0 ∨ ∃ x∈S, f x=B) ∧ (S.card:ℝ) ≤ 1 + X/(R+Y)*B := by
  by_cases hn : S.Nonempty
  swap
  · exact ⟨0,Or.inl rfl,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image f hn
  refine ⟨f z,Or.inr ⟨z,hz,rfl⟩,?_⟩
  have hb (x : Pt) (hx : x∈S) :
      Y ≤ dist x p ∧ dist x p ≤ Y + X/(R+Y)*f z := by
    obtain ⟨hu,hv,heq⟩ := hh x hx
    have hd := dist_nonneg (x:=x) (y:=p)
    have hX := hu.trans hv
    have hm : 0 < R+Y := by positivity
    have hp : dist x p ≤ Y + X/(R+Y)*f x := by
      have hR : R*f x ≤ X*dist x p := by
        have hsq := pow_le_pow_left₀ hu hv 2
        have hk : (R*f x)^2 ≤ (X*dist x p)^2 := by
          rw [mul_pow,mul_pow,he,heq]
          nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg Y)]
        nlinarith [show 0≤X*dist x p by positivity,show 0≤R*f x by positivity]
      have hmul : (R+Y)*f x^2 ≤ X*f x*(dist x p+Y) := by
        nlinarith [mul_le_mul_of_nonneg_right hR hu,
          mul_le_mul_of_nonneg_right hv (show 0≤Y*f x by positivity)]
      rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hm]
      apply le_of_mul_le_mul_right _ (show 0 < dist x p + Y by positivity)
      nlinarith [congrArg (fun t => (R+Y)*t) heq]
    exact ⟨by nlinarith [sq_nonneg (f x)],hp.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hmax _ hx) (by positivity)) _)⟩
  have hsep (x : Pt) (hx : x∈S) (y : Pt) (hy' : y∈S) (hne : x≠y) :
      1 ≤ |dist x p - dist y p| := by
    apply hs _ _ _ _ (hsub hx) hpp (hsub hy') hpp
    intro he'
    apply hne (hi _ hx _ hy' ?_)
    have hx' := hh x hx
    have hy'' := hh y hy'
    rw [he'] at hx'
    nlinarith [hx'.2.2,hy''.2.2,hx'.1,hy''.1]
  linarith [packed S (fun x => dist x p) _ _ hb hsep hn]

def axis (A : Finset Pt) (f : Pt → ℝ) : Finset Pt := by
  classical
  exact A.filter (fun x => f x=0)

lemma ax {A : Finset Pt} {f : Pt → ℝ} {x : Pt} : x∈axis A f ↔ x∈A ∧ f x=0 := by
  simp [axis]

lemma axis_score (A : Finset Pt) (f g : Pt → ℝ) (p : Pt) (Y X R : ℝ)
    (hs : DistancesSeparated A) (hpp : p∈A) (hp : f p=0) (hy0 : |g p|=Y)
    (hm : ∀ x y, dist x y ^ 2 = (f x-f y)^2 + (g x-g y)^2)
    (hX : ∀ x∈A, |f x|≤X) (hx : 0<X) (hy : 0<Y)
    (hr : 0<R) (he : R^2=X^2+Y^2) :
    ((axis A g).card:ℝ) ≤ 2 + X/(R+Y)*diam (A : Set Pt) := by
  classical
  let S := (axis A g).filter (fun x => 0 ≤ f x)
  let T := (axis A g).filter (fun x => ¬0 ≤ f x)
  have heq : S.card + T.card = (axis A g).card := card_filter_add_card_filter_not _
  have ps (x : Pt) (h : x∈S) : x∈A ∧ g x=0 ∧ 0≤f x := by
    simpa [S,ax,and_assoc] using h
  have pt (x : Pt) (h : x∈T) : x∈A ∧ g x=0 ∧ f x<0 := by
    simpa [T,ax,and_assoc] using h
  have hline (x y : Pt) (h : g x=0) (h' : g y=0) :
      dist x y=|f x-f y| := by
    have hu := hm x y
    rw [h,h',sub_self] at hu
    nlinarith [dist_nonneg (x:=x) (y:=y),abs_nonneg (f x-f y),sq_abs (f x-f y)]
  have hid (x y : Pt) (h : g x=0) (h' : g y=0) (hh : f x=f y) : x=y := by
    apply dist_eq_zero.mp
    simp [hline _ _ h h',hh]
  have hpin (x : Pt) (h : g x=0) : dist x p^2=f x^2+Y^2 := by
    rw [hm,h,hp,← hy0]
    simp
  obtain ⟨B,hB,hb⟩ := ray A S f p Y X R hs hpp (fun x h => (ps x h).1)
    (fun x h => ⟨(ps x h).2.2,(abs_le.mp (hX x (ps x h).1)).2,hpin x (ps x h).2.1⟩)
    (fun x h y k => hid x y (ps x h).2.1 (ps y k).2.1) hy hr he
  obtain ⟨C,hC,hc⟩ := ray A T (fun x => -f x) p Y X R hs hpp (fun x h => (pt x h).1)
    (fun x h => ⟨neg_nonneg.mpr (pt x h).2.2.le,by linarith [(abs_le.mp (hX x (pt x h).1)).1],
      by rw [neg_sq,hpin x (pt x h).2.1]⟩)
    (fun x h y k hh => hid x y (pt x h).2.1 (pt y k).2.1 (neg_injective hh)) hy hr he
  have span (x : Pt) (h : x∈A) (y : Pt) (k : y∈A) :
      f x - f y ≤ diam (A : Set Pt) := by
    have hl := dist_le_diam_of_mem A.finite_toSet.isBounded h k
    have hu : f x-f y ≤ dist x y := by
      nlinarith only [hm x y,dist_nonneg (x:=x) (y:=y),sq_nonneg (g x-g y)]
    exact hu.trans hl
  have hd : B+C ≤ diam (A : Set Pt) := by
    rcases hB with rfl|⟨x,hh,rfl⟩ <;> rcases hC with rfl|⟨y,hk,rfl⟩
    · simpa using (diam_nonneg (s:=(A:Set Pt)))
    · linarith [span p hpp y (pt y hk).1]
    · linarith [span x (ps x hh).1 p hpp]
    · linarith [span x (ps x hh).1 y (pt y hk).1]
  rw [← heq,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hd (show 0≤X/(R+Y) by positivity)]

lemma combine {x y r D n : ℝ} (hx : 0<x) (hy : 0<y) (hr : 0<r)
    (he : r^2=x^2+y^2) (hd : r≤D) (hn : 68≤n)
    (hb : n ≤ 4 + x/(r+y)*D + y/(r+x)*D)
    (hw : x≤y^2) (hv : y≤x^2) : n-1≤D := by
  have eq : 1 - x/(r+y) - y/(r+x) = x*y/((r+y)*(r+x)) := by
    have hu : 0 < r+y := by positivity
    have ht : 0 < r+x := by positivity
    field_simp
    nlinarith
  by_contra! h
  have Dpos := hr.trans_le hd
  have hmin : x*y*D < 3*((r+y)*(r+x)) := by
    have hk : (1 - x/(r+y) - y/(r+x))*D < 3 := by linarith
    rw [eq,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hk
    exact hk
  have hx' : x≤r := by nlinarith
  have hy' : y≤r := by nlinarith
  have hD : 64 ≤ D := by
    have hl := mul_nonneg (show 0≤x*y/((r+y)*(r+x)) by positivity) Dpos.le
    rw [← eq] at hl
    linarith
  have hsum : r≤x+y := by nlinarith
  have hsum : r≤x+y := by nlinarith
  have bound : 3*((r+y)*(r+x)) ≤ 6*(x^2+y^2)+9*x*y := by
    nlinarith [mul_le_mul_of_nonneg_right hsum (show 0≤x+y by positivity)]
  have scale (u v : ℝ) (hu : 0<u) (hv : 0<v) (huv : u≤v^2) (hd' : u≤D) :
      8*u ≤ D*v := by
    have hh : (8*u)^2 ≤ (D*v)^2 := by
      have h₀ := mul_le_mul_of_nonneg_left huv hu.le
      have h₁ := mul_le_mul_of_nonneg_right hd' (sq_nonneg v)
      have h₂ := mul_le_mul_of_nonneg_right hD (show 0≤D*v^2 by positivity)
      nlinarith only [h₀,h₁,h₂]
    nlinarith only [hh,show 0≤D*v by positivity,hu]
  rcases le_total x y with hxy|hxy
  · have hh := scale y x hy hx hv (hy'.trans hd)
    nlinarith only [hmin,bound,mul_le_mul_of_nonneg_right hh hy.le,
      mul_le_mul_of_nonneg_left hxy hx.le,
      mul_le_mul_of_nonneg_right hD (show 0≤x*y by positivity)]
  · have hh := scale x y hx hy hw (hx'.trans hd)
    nlinarith only [hmin,bound,mul_le_mul_of_nonneg_right hh hx.le,
      mul_le_mul_of_nonneg_left hxy hy.le,
      mul_le_mul_of_nonneg_right hD (show 0≤x*y by positivity)]

variable {A : Finset Pt} {u v : Pt}

lemma spaced (hs : DistancesSeparated A) {x y : Pt} (hx : x∈A) (hy : y∈A)
    (hne : x≠y) : 1 ≤ dist x y := by
  have hh := hs x y x x hx hy hx hx (by simpa using hne)
  simpa [abs_of_nonneg dist_nonneg] using hh

lemma dist_sep {p q r s : Pt} (hs : DistancesSeparated A)
    (hp : p∈A) (hq : q∈A) (hr : r∈A) (ht : s∈A) (hl : dist p q < dist r s) :
    dist p q + 1 ≤ dist r s := by
  have hh := hs r s p q hr ht hp hq hl.ne'
  rw [abs_of_pos (sub_pos.mpr hl)] at hh
  linarith

lemma outer (hs : DistancesSeparated A) (hu : u∈A) (hv : v∈A)
    (hh : dist u v=1) {p q : Pt} (hp : p∈A) (hq : q∈A)
    (ha : Y u v p=0) (hb : X u v q=0) (hw : 1/2 < |X u v p|) :
    |X u v p| ≤ |Y u v q|^2 ∧ |Y u v q| ≤ |X u v p|^2 := by
  obtain ⟨hu₁,hv₁,hu₂,hv₂⟩ := horizontal hh
  have he := metric_eq hh p q
  rw [ha,hb,sub_zero,zero_sub,neg_sq] at he
  have hx : ∃ t ∈ A, dist p t = |X u v p|-1/2 := by
    rcases le_total 0 (X u v p) with hl|hl
    · have h := metric_eq hh p v
      rw [ha,hv₁,hv₂] at h
      rw [abs_of_nonneg hl] at hw ⊢
      exact ⟨v,hv,by nlinarith only [h,hw,dist_nonneg (x:=p) (y:=v)]⟩
    · have h := metric_eq hh p u
      rw [ha,hu₁,hu₂] at h
      rw [abs_of_nonpos hl] at hw ⊢
      exact ⟨u,hu,by nlinarith only [h,hw,dist_nonneg (x:=p) (y:=u)]⟩
  obtain ⟨t,ht,heq⟩ := hx
  have hi := metric_eq hh q u
  rw [hb,hu₁,hu₂] at hi
  rw [← sq_abs (X u v p),← sq_abs (Y u v q)] at he
  have hm : dist p t < dist p q := by
    rw [heq]
    nlinarith only [hw,he,dist_nonneg (x:=p) (y:=q),sq_nonneg (|Y u v q|)]
  have hk : dist q u < dist p q := by
    nlinarith only [he,hi,hw,sq_abs (Y u v q),dist_nonneg (x:=q) (y:=u),dist_nonneg (x:=p) (y:=q)]
  have hs₁ := dist_sep hs hp ht hp hq hm
  have hs₂ := dist_sep hs hq hu hp hq hk
  rw [heq] at hs₁
  have huq : |Y u v q| ≤ dist q u := by
    nlinarith only [hi,sq_abs (Y u v q),dist_nonneg (x:=q) (y:=u),abs_nonneg (Y u v q)]
  constructor
  · nlinarith only [he,hs₁,hw]
  · nlinarith only [he,huq,hs₂,abs_nonneg (Y u v q)]

lemma other_axis (hh : dist u v=1) {p q : Pt} (hp : X u v p=0) (hq : X u v q=0) :
    dist p q = |Y u v p-Y u v q| := by
  have he := metric_eq hh p q
  rw [hp,hq] at he
  nlinarith only [he,dist_nonneg (x:=p) (y:=q),sq_abs (Y u v p-Y u v q),
    abs_nonneg (Y u v p-Y u v q)]

lemma radial (hh : dist u v=1) {p : Pt} (hp : X u v p=0) :
    dist p u ^ 2 = Y u v p ^ 2 + 1/4 := by
  obtain ⟨hu₁,_,hu₂,_⟩ := horizontal hh
  rw [metric_eq hh,hp,hu₁,hu₂]
  ring

lemma no_short (hs : DistancesSeparated A) (hu : u∈A) (hv : v∈A)
    (hh : dist u v=1) {p q : Pt} (hp : p∈A) (hq : q∈A)
    (ha : X u v p=0) (hb : X u v q=0) (hl : 4 ≤ |Y u v q|) :
    2 ≤ dist p u := by
  have hpu := radial hh ha
  have hqu := radial hh hb
  have hge := spaced hs hp hu (by
    rintro rfl
    linarith [(horizontal hh).1])
  by_cases he : dist p u=1
  swap
  · have := dist_sep hs hu hv hp hu (by rw [hh];exact lt_of_le_of_ne hge (Ne.symm he))
    linarith
  rw [he] at hpu
  have hsmall : 4/5 < |Y u v p| ∧ |Y u v p| < 9/10 := by
    constructor <;> nlinarith only [hpu,sq_abs (Y u v p),abs_nonneg (Y u v p)]
  have hdiff : |Y u v q| ≤ dist q u ∧ dist q u < |Y u v q|+1/10 := by
    constructor <;> nlinarith only [hl,hqu,sq_abs (Y u v q),dist_nonneg (x:=q) (y:=u)]
  have hdist := other_axis hh ha hb
  have hpm : dist p q=|Y u v q|+|Y u v p| ∨ dist p q=|Y u v q|-|Y u v p| := by
    rw [hdist]
    simp only [abs_eq_max_neg] at hl ⊢
    grind
  have hd := hs p q q u hp hq hq hu (by rcases hpm with h|h <;> linarith)
  rw [ge_iff_le,le_abs] at hd
  rcases hpm with h|h <;> rcases hd with h'|h' <;> linarith

lemma two_only (hs : DistancesSeparated A) (hu : u∈A) (hv : v∈A)
    (hh : dist u v=1) (hx : ∀ p∈A, |X u v p| ≤ 1/2)
    (hn : 68 ≤ A.card) : (A.card:ℝ)-1 ≤ diam (A : Set Pt) := by
  classical
  let S := axis A (X u v)
  have incl : A ⊆ insert u (insert v S) := by
    intro x h
    by_cases h₁ : x=u
    · simp [h₁]
    by_cases h₂ : x=v
    · simp [h₂]
    suffices he : X u v x=0 from mem_insert_of_mem (mem_insert_of_mem (ax.mpr ⟨h,he⟩))
    rcases on_axes hu hv hh hs x h with he|he
    · exact he
    have hu' := spaced hs h hu h₁
    have hv' := spaced hs h hv h₂
    have e := metric_eq hh x u
    have f := metric_eq hh x v
    obtain ⟨ha,hb,hc,hd⟩ := horizontal hh
    rw [ha,hc,he] at e
    rw [hb,hd,he] at f
    nlinarith only [hu',hv',e,f,sq_abs (X u v x),hx x h,abs_nonneg (X u v x)]
  have hc : A.card ≤ S.card+2 := by
    have := card_le_card incl
    have := card_insert_le u (insert v S)
    have := card_insert_le v S
    omega
  have hc' : (A.card:ℝ) ≤ S.card+2 := by exact_mod_cast hc
  have hne := card_pos.mp (by omega : 0<S.card)
  have hS (x : Pt) (h : x ∈ S) := (ax.mp (show x ∈ axis A (X u v) from h))
  have sp (x : Pt) (h : x ∈ S) (y : Pt) (k : y ∈ S) (he : x≠y) :
      1 ≤ |Y u v x - Y u v y| := by
    rw [← other_axis hh (hS x h).2 (hS y k).2]
    exact spaced hs (hS x h).1 (hS y k).1 he
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image (fun x => |Y u v x|) hne
  have hlarge : 4 ≤ |Y u v q| := by
    have hp := packed S (Y u v) (-|Y u v q|) |Y u v q|
      (fun x h => abs_le.mp (hmax x h)) sp hne
    linarith [show (68:ℝ)≤A.card by exact_mod_cast hn]
  have radial_min (x : Pt) (h : x∈S) : 2 ≤ dist x u :=
    no_short hs hu hv hh (hS x h).1 (hS q hq).1 (hS x h).2 (hS q hq).2 hlarge
  have hgap (x : Pt) (h : x∈S) : 3/2 ≤ |Y u v x| := by
    nlinarith only [radial_min x h,radial hh (hS x h).2,sq_abs (Y u v x),abs_nonneg (Y u v x)]
  by_cases inj : Set.InjOn (fun x => dist x u) (S:Set Pt)
  · have hpin (x : Pt) (h : x∈S) (y : Pt) (k : y∈S) (he : x≠y) :
        1 ≤ |dist x u - dist y u| :=
      hs x u y u (hS x h).1 hu (hS y k).1 hu (fun e => he (inj h k e))
    have := packed S (fun x => dist x u) 2 (diam (A:Set Pt))
      (fun x h => ⟨radial_min x h,dist_le_diam_of_mem A.finite_toSet.isBounded
        (hS x h).1 hu⟩) hpin hne
    linarith
  let P := S.filter (fun x => 0≤Y u v x)
  let N := S.filter (fun x => ¬0≤Y u v x)
  have count : P.card + N.card = S.card := card_filter_add_card_filter_not _
  have both : P.Nonempty ∧ N.Nonempty := by
    by_contra hb
    apply inj
    intro x h y k he
    change dist x u = dist y u at he
    have heq : Y u v x ^ 2 = Y u v y ^ 2 := by
      have hh' := radial hh (hS x h).2
      rw [he] at hh'
      linarith only [hh',radial hh (hS y k).2]
    by_contra hne'
    have h₀ := sp x h y k hne'
    have hsign : (0≤Y u v x ∧ ¬0≤Y u v y) ∨ (0≤Y u v y ∧ ¬0≤Y u v x) := by
      rw [le_abs] at h₀
      have hh' : Y u v x = Y u v y ∨ Y u v x = -Y u v y :=
        sq_eq_sq_iff_eq_or_eq_neg.mp heq
      grind
    rcases hsign with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · exact hb ⟨⟨x,mem_filter.mpr ⟨h,ha⟩⟩,⟨y,mem_filter.mpr ⟨k,hb'⟩⟩⟩
    exact hb ⟨⟨y,mem_filter.mpr ⟨k,ha⟩⟩,⟨x,mem_filter.mpr ⟨h,hb'⟩⟩⟩
  obtain ⟨x,hx',hpx⟩ := P.exists_max_image (Y u v) both.1
  obtain ⟨y,hy',hny⟩ := N.exists_min_image (Y u v) both.2
  have hP := packed P (Y u v) (3/2) (Y u v x) (by
    intro t ht
    obtain ⟨ht',h₀⟩ := mem_filter.mp ht
    exact ⟨by simpa [abs_of_nonneg h₀] using hgap t ht', hpx _ ht⟩)
    (fun _ h _ k => sp _ (mem_filter.mp h).1 _ (mem_filter.mp k).1) both.1
  have hN := packed N (Y u v) (Y u v y) (-(3/2)) (by
    intro t ht
    obtain ⟨ht',h₀⟩ := mem_filter.mp ht
    have he := hgap t ht'
    rw [abs_of_neg (not_le.mp h₀)] at he
    exact ⟨hny _ ht,by linarith⟩)
    (fun _ h _ k => sp _ (mem_filter.mp h).1 _ (mem_filter.mp k).1) both.2
  obtain ⟨hx0,hx1⟩ := hS x (mem_filter.mp hx').1
  obtain ⟨hy0,hy1⟩ := hS y (mem_filter.mp hy').1
  have hd := dist_le_diam_of_mem A.finite_toSet.isBounded hx0 hy0
  rw [other_axis hh hx1 hy1] at hd
  rw [← count,Nat.cast_add] at hc'
  linarith [le_abs_self (Y u v x-Y u v y)]

lemma flat (hs : DistancesSeparated A) (hu : u∈A) (hh : dist u v=1)
    (hy : ∀ p∈A, Y u v p=0) : (A.card:ℝ)-1 ≤ diam (A : Set Pt) := by
  have ne : A.Nonempty := ⟨u,hu⟩
  obtain ⟨p,hp,hmin⟩ := A.exists_min_image (X u v) ne
  obtain ⟨q,hq,hmax⟩ := A.exists_max_image (X u v) ne
  have he (x : Pt) (h : x∈A) (y : Pt) (k : y∈A) : dist x y=|X u v x-X u v y| := by
    have hu := metric_eq hh x y
    rw [hy x h,hy y k] at hu
    nlinarith only [hu,dist_nonneg (x:=x) (y:=y),sq_abs (X u v x-X u v y),
      abs_nonneg (X u v x-X u v y)]
  have hs' (x : Pt) (h : x∈A) (y : Pt) (k : y∈A) (hne : x≠y) :
      1 ≤ |X u v x-X u v y| := by rw [← he _ h _ k];exact spaced hs h k hne
  have hb := packed A (X u v) _ _ (fun x hx => ⟨hmin x hx,hmax x hx⟩) hs' ne
  have hd := dist_le_diam_of_mem A.finite_toSet.isBounded hq hp
  rw [he q hq p hp,abs_of_nonneg (sub_nonneg.mpr (hmin _ hq))] at hd
  linarith

theorem unit_pair (hs : DistancesSeparated A) (hu : u∈A) (hv : v∈A)
    (hh : dist u v=1) (hn : 68≤A.card) :
    (A.card:ℝ)-1 ≤ diam (A : Set Pt) := by
  classical
  have ne : A.Nonempty := ⟨u,hu⟩
  obtain ⟨p,hp,hmax⟩ := A.exists_max_image (fun z => |X u v z|) ne
  obtain ⟨q,hq,hmay⟩ := A.exists_max_image (fun z => |Y u v z|) ne
  by_cases hx : |X u v p| ≤ 1/2
  · exact two_only hs hu hv hh (fun z hz => (hmax _ hz).trans hx) hn
  have hx' : 0 < |X u v p| := by linarith
  by_cases hy : Y u v q=0
  · apply flat hs hu hh
    intro x h
    exact abs_nonpos_iff.mp ((hmay x h).trans (by rw [hy,abs_zero]))
  have hy' := abs_pos.mpr hy
  have hp0 : Y u v p = 0 := (on_axes hu hv hh hs p hp).resolve_left (abs_pos.mp hx')
  have hq0 : X u v q = 0 := (on_axes hu hv hh hs q hq).resolve_right hy
  have he : dist p q ^ 2 = |X u v p|^2 + |Y u v q|^2 := by
    rw [metric_eq hh,hp0,hq0,zero_sub,sub_zero,neg_sq,sq_abs,sq_abs]
  have hr : 0 < dist p q := by nlinarith [dist_nonneg (x:=p) (y:=q)]
  have h₁ := axis_score A (X u v) (Y u v) q _ _ _ hs hq hq0 rfl
    (metric_eq hh) hmax hx' hy' hr he
  have h₂ := axis_score A (Y u v) (X u v) p _ _ _ hs hp hp0 rfl
    (fun x y => by rw [metric_eq hh,add_comm]) hmay hy' hx' hr (by rw [he,add_comm])
  have hu' : A ⊆ axis A (X u v) ∪ axis A (Y u v) := by
    intro x h
    rw [mem_union,ax,ax]
    exact (on_axes hu hv hh hs x h).imp (fun he => ⟨h,he⟩) (fun he => ⟨h,he⟩)
  have hc : (A.card:ℝ) ≤ (axis A (X u v)).card + ((axis A (Y u v)).card:ℝ) := by
    exact_mod_cast (card_le_card hu').trans (card_union_le _ _)
  obtain ⟨hw,hz⟩ := outer hs hu hv hh hp hq hp0 hq0 (not_le.mp hx)
  exact combine hx' hy' hr he (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
    (by exact_mod_cast hn) (by linarith only [h₁,h₂,hc]) hw hz

end
end UnitAxes

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1.H1 := by
  intro A hs hn u hu v hv hh
  exact UnitAxes.unit_pair hs hu hv hh hn
