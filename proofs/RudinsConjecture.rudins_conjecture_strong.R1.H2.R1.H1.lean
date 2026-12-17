import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1

/-! A weighted sign bound for squares in arithmetic progressions.

Fix the smallest root as reference. Each prime power dividing the step
contributes a sign according to the doubled root modulo that power.
For two roots, the agreeing prime powers divide twice the difference
and the disagreeing ones divide twice the sum. A constant extra
coordinate balances these inequalities regardless of the initial
term. The second moment of the resulting Gram matrix bounds the
size of the square set. All logarithms are natural. -/

namespace SquareCode
open Finset Real
noncomputable section

variable {ι J : Type}

def dot (D : Finset J) (w : J → ℝ) (s : J → ι → ℝ) (x y : ι) :=
  ∑ j ∈ D, w j * s j x * s j y

theorem energy (S : Finset ι) (D : Finset J) (w : J → ℝ) (s : J → ι → ℝ)
    (hw : ∀ j ∈ D, 0 ≤ w j) (hs : ∀ j ∈ D, ∀ x ∈ S, s j x ^ 2 = 1) :
    (S.card:ℝ)^2 * (∑ j ∈ D, w j ^ 2) ≤ ∑ x ∈ S, ∑ y ∈ S, dot D w s x y ^ 2 := by
  let f (i j : J) (x : ι) := s i x * s j x
  have he (x y : ι) : dot D w s x y ^ 2 =
      ∑ i ∈ D, ∑ j ∈ D, w i*w j * (f i j x * f i j y) := by
    rw [sq,dot,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold f;ring
  simp_rw [he]
  have hx (x : ι) : (∑ y ∈ S, ∑ i ∈ D, ∑ j ∈ D, w i*w j * (f i j x * f i j y)) =
      ∑ i ∈ D, ∑ j ∈ D, ∑ y ∈ S, w i*w j * (f i j x * f i j y) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp_rw [hx]
  rw [sum_comm (s:=S) (t:=D),mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm (s:=S) (t:=D)]
  have hxy (j : J) : (∑ x ∈ S, ∑ y ∈ S, w i * w j * (f i j x * f i j y)) =
      w i * w j * (∑ x ∈ S, f i j x)^2 := by
    rw [sq,sum_mul,mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum,mul_sum]
  simp_rw [hxy]
  have hu : (∑ x ∈ S, f i i x) = S.card := by
    calc
      _ = ∑ _x ∈ S, (1:ℝ) := sum_congr rfl fun x hx => by
        simpa [f,sq] using hs i hi x hx
      _ = _ := by simp
  apply le_trans _ (single_le_sum (f:=fun j => w i * w j * (∑ x ∈ S, f i j x)^2)
    (fun j hj => mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)) hi)
  rw [hu]
  exact le_of_eq (by ring)

theorem welch [DecidableEq ι] (S : Finset ι) (D : Finset J) (w : J → ℝ) (s : J → ι → ℝ)
    (hw : ∀ j ∈ D, 0 ≤ w j) (hs : ∀ j ∈ D, ∀ x ∈ S, s j x ^ 2 = 1)
    (L : ℝ) (hb : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |dot D w s x y| ≤ L) :
    (S.card:ℝ)^2 * (∑ j ∈ D, w j)^2 ≤
      D.card * (S.card:ℝ) * ((∑ j ∈ D, w j)^2 + (S.card:ℝ)*L^2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hu (x : ι) (hx : x ∈ S) : (∑ y ∈ S, dot D w s x y ^ 2) ≤
      (∑ j ∈ D, w j)^2 + (S.card:ℝ)*L^2 := by
    have hh : dot D w s x x = ∑ j ∈ D, w j := by
      exact sum_congr rfl fun j hj => by rw [mul_assoc,← sq,hs j hj x hx,mul_one]
    calc
      _ ≤ ∑ y ∈ S, ((if x=y then (∑ j ∈ D, w j)^2 else 0)+L^2) := by
        refine sum_le_sum fun y hy => ?_
        by_cases he : x=y
        · subst y
          simp [hh,sq_nonneg]
        rw [if_neg he,zero_add,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x hx y hy he) 2
      _ = _ := by rw [sum_add_distrib,sum_ite_eq,if_pos hx,sum_const,nsmul_eq_mul]
  have he := (energy S D w s hw hs).trans (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul] at he
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs (sq_nonneg (S.card:ℝ))
    _ = (D.card:ℝ)*((S.card:ℝ)^2 * (∑ j ∈ D, w j^2)) := by ring
    _ ≤ _ := by rw [mul_assoc (D.card:ℝ) (S.card:ℝ)];gcongr

def pp (q p : ℕ) := p ^ q.factorization p

lemma pp_dvd {p q : ℕ} (hq : 0<q) (hp : p.Prime) : pp q p ∣ q :=
  (hp.pow_dvd_iff_le_factorization hq.ne').mpr le_rfl

lemma side {p q x y : ℕ} (hp : p.Prime) (hq : 0<q)
    (hx : ¬ p ∣ x) (hxy : y < x) (h : q ∣ (x-y)*(x+y)) :
    pp q p ∣ 2*(x-y) ∨ pp q p ∣ 2*(x+y) := by
  let d := x-y
  let u := x+y
  have hd : d ≠ 0 := by unfold d;omega
  have hu : u ≠ 0 := by unfold u;omega
  have ht := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hd hu)).mp
    ((pp_dvd hq hp).trans h)
  rw [Nat.factorization_mul hd hu,Finsupp.add_apply] at ht
  change pp q p ∣ 2*d ∨ pp q p ∣ 2*u
  unfold pp
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠(0:ℕ)) hd),
    hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠(0:ℕ)) hu),
    Nat.factorization_mul (by decide) hd,Nat.factorization_mul (by decide) hu,
    Finsupp.add_apply,Finsupp.add_apply]
  by_contra! hno
  let t := (2:ℕ).factorization p + 1
  have hd' : p^t ∣ d := (hp.pow_dvd_iff_le_factorization hd).mpr (by unfold t;omega)
  have hu' : p^t ∣ u := (hp.pow_dvd_iff_le_factorization hu).mpr (by unfold t;omega)
  have he : d+u=2*x := by unfold d u;omega
  have hl := dvd_add hd' hu'
  rw [he] at hl
  have hc : x.Coprime (p^t) := hp.coprime_pow_of_not_dvd hx
  have hh := (hp.pow_dvd_iff_le_factorization (by decide : (2:ℕ)≠0)).mp
    (hc.symm.dvd_of_dvd_mul_right hl)
  exact (Nat.not_succ_le_self _) hh

def root (q a x : ℕ) : Prop := ∃ i : ℕ, x*x = q*i+a

lemma rel {q a x y p : ℕ} (hq : 0<q) (hc : Nat.Coprime q a) (hp : p ∈ q.primeFactors)
    (hx : root q a x) (hy : root q a y) (hlt : y<x) :
    (↑(2*x) : ZMod (pp q p)) = ↑(2*y) ∨
    (↑(2*x) : ZMod (pp q p)) = -↑(2*y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  have hx' : ¬p ∣ x := by
    intro hd
    have hh := dvd_mul_of_dvd_left hd x
    rw [hi] at hh
    exact hprime.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpq
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpq i)).mpr hh))
  have hs : q ∣ (x-y)*(x+y) := by
    have he : (x-y)*(x+y)+q*j=q*i := by
      zify [hlt.le] at *
      nlinarith
    exact (Nat.dvd_add_iff_left (dvd_mul_right q j)).mpr (he ▸ dvd_mul_right q i)
  rcases side hprime hq hx' hlt hs with h|h
  · left
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [show 2*(x-y)=2*x-2*y by omega,Nat.cast_sub (by omega)] at hh
    exact sub_eq_zero.mp hh
  · right
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [mul_add,Nat.cast_add] at hh
    exact eq_neg_of_add_eq_zero_left hh

lemma pack_dvd {q n : ℕ} {S : Finset ℕ} (hs : S ⊆ q.primeFactors)
    (h : ∀ p ∈ S, pp q p ∣ n) : (∏ p ∈ S, pp q p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have hc : (pp q p).Coprime (∏ r ∈ S, pp q r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hs (mem_insert_self _ _)))
        (Nat.prime_of_mem_primeFactors (hs (mem_insert_of_mem hr))) (by rintro rfl;contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self _ _))
      (ih (fun _ hx => hs (mem_insert_of_mem hx)) (fun _ hx => h _ (mem_insert_of_mem hx)))

def phase (q u p x : ℕ) : ℝ :=
  if (↑(2*x) : ZMod (pp q p)) = ↑(2*u) then 1 else -1

def weight (q p : ℕ) := log (pp q p : ℝ)

lemma unit_sign (q u p x : ℕ) : phase q u p x ^ 2 = 1 := by
  unfold phase
  split <;> norm_num

lemma sign_val {q a x u p : ℕ} (hq : 0<q) (hc : Nat.Coprime q a)
    (hu : root q a u) (hp : p ∈ q.primeFactors) (hx : root q a x)
    (hle : u ≤ x) (h : phase q u p x ≠ 1) :
    (↑(2*x) : ZMod (pp q p)) = -↑(2*u) := by
  have hn : (↑(2*x) : ZMod (pp q p)) ≠ ↑(2*u) := by
    intro he
    exact h (if_pos he)
  exact (rel hq hc hp hx hu (lt_of_le_of_ne hle (by rintro rfl;contradiction))).resolve_left hn

lemma signs {q a x y u p : ℕ} (hq : 0<q) (hc : Nat.Coprime q a)
    (hu : root q a u) (hp : p ∈ q.primeFactors) (hx : root q a x) (hy : root q a y)
    (hux : u ≤ x) (huy : u ≤ y) (hlt : y < x) :
    (phase q u p x = phase q u p y → pp q p ∣ 2*(x-y)) ∧
    (phase q u p x ≠ phase q u p y → pp q p ∣ 2*(x+y)) := by
  have sx := sign_val hq hc hu hp hx hux
  have sy := sign_val hq hc hu hp hy huy
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,
    show 2*(x-y)=2*x-2*y by omega,Nat.cast_sub (by omega),mul_add,Nat.cast_add,
    sub_eq_zero,add_eq_zero_iff_eq_neg]
  by_cases ex : (↑(2*x) : ZMod (pp q p)) = ↑(2*u)
  · rw [show phase q u p x = 1 from if_pos ex]
    by_cases ey : (↑(2*y) : ZMod (pp q p)) = ↑(2*u)
    · rw [show phase q u p y = 1 from if_pos ey,ex,ey]
      simp
    have py : phase q u p y = -1 := if_neg ey
    rw [sy (by rw [py];norm_num),ex,neg_neg]
    exact ⟨by rw [py];norm_num,fun _ => rfl⟩
  have px : phase q u p x = -1 := if_neg ex
  rw [sx (by rw [px];norm_num),px]
  by_cases ey : (↑(2*y) : ZMod (pp q p)) = ↑(2*u)
  · rw [show phase q u p y = 1 from if_pos ey,ey]
    norm_num
  have py : phase q u p y = -1 := if_neg ey
  rw [sy (by rw [py];norm_num),py]
  simp

lemma pp_pos {q p : ℕ} (hp : p ∈ q.primeFactors) : 0 < pp q p :=
  pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma weights {q : ℕ} (hq : 0 < q) :
    ∑ p ∈ q.primeFactors, weight q p = log q := by
  have h : (∏ p ∈ q.primeFactors, (pp q p:ℝ)) = q := by
    norm_cast
    exact (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  unfold weight
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (pp_pos hp).ne'),h]

lemma subtotal {q n : ℕ} (hn : 0<n) (F : ℕ → Prop) [DecidablePred F]
    (hd : ∀ p ∈ q.primeFactors, F p → pp q p ∣ n) :
    (∑ p ∈ q.primeFactors, if F p then weight q p else 0) ≤ log n := by
  let S := q.primeFactors.filter F
  have hs : S ⊆ q.primeFactors := filter_subset _ _
  have hu := Nat.le_of_dvd hn (pack_dvd hs (fun p hp => hd p (hs hp) (mem_filter.mp hp).2))
  have hl : 0 < ∏ p ∈ S, (pp q p:ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast pp_pos (hs hp))
  rw [← sum_filter]
  change ∑ p ∈ S, log (pp q p:ℝ) ≤ log n
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (pp_pos (hs hp)).ne')]
  exact Real.log_le_log hl (by exact_mod_cast hu)

lemma estimate {q a x y u : ℕ} (hq : 0<q) (hc : Nat.Coprime q a)
    (hu : root q a u) (hx : root q a x) (hy : root q a y)
    (hux : u ≤ x) (huy : u ≤ y) (hlt : y < x) :
    let B := dot q.primeFactors (weight q) (phase q u) x y
    log q - 2*log (↑(2*(x+y)) : ℝ) ≤ B ∧ B ≤ 2*log (↑(2*(x-y)) : ℝ) - log q := by
  classical
  intro B
  let F (p : ℕ) := phase q u p x = phase q u p y
  have hl := subtotal (q:=q) (show 0<2*(x+y) by omega) (fun p => ¬ F p)
    (fun p hp => (signs hq hc hu hp hx hy hux huy hlt).2)
  have hr := subtotal (q:=q) (show 0<2*(x-y) by omega) F
    (fun p hp => (signs hq hc hu hp hx hy hux huy hlt).1)
  have he : B = 2*(∑ p ∈ q.primeFactors, if F p then weight q p else 0) - log q ∧
      B = log q - 2*(∑ p ∈ q.primeFactors, if ¬F p then weight q p else 0) := by
    rw [← weights hq,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    constructor <;> refine sum_congr rfl fun p _ => ?_ <;>
      simp only [F,phase] <;> split <;> split <;> norm_num <;> ring
  constructor <;> linarith [he.1,he.2]

def shift (q N R : ℕ) := log (↑(q*N+R^2) : ℝ) - log (↑(q*N) : ℝ)

lemma center {q N R x y : ℕ} (hq : 0<q) (hn : 0<N)
    (hlt : y<x) (hr : x≤R) (hspan : R*R ≤ y*y+q*N)
    {B : ℝ} (hb : log q - 2*log (↑(2*(x+y)) : ℝ) ≤ B ∧
       B ≤ 2*log (↑(2*(x-y)) : ℝ) - log q) :
    |shift q N R + B| ≤ log (16*(N:ℝ)) := by
  let M := q*N+R^2
  have hp := Nat.mul_pos hq hn
  have hm : 0<M := by unfold M;omega
  have hd : (x-y)*R ≤ q*N := by
    have := Nat.mul_le_mul_right R (show x-y ≤ R-y by omega)
    have h : (R-y)*R + y*y ≤ R*R := by
      zify [show y≤R by omega]
      nlinarith
    omega
  have he : (x-y)^2 ≤ q*N := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ (show x-y≤R by omega)).trans hd
  have hu : M*(2*(x-y))^2 ≤ 16*(q*N)^2 := by
    have hf := Nat.pow_le_pow_left hd 2
    have hg := Nat.mul_le_mul_left (q*N) he
    unfold M
    nlinarith [sq_nonneg (q*N)]
  have hw : (2*(x+y))^2 ≤ 16*M := by
    have h := Nat.pow_le_pow_left (show 2*(x+y) ≤ 4*R by omega) 2
    unfold M
    nlinarith
  have hy : 0 < 2*(x+y) := by omega
  have hx : 0 < 2*(x-y) := by omega
  have hl := Real.log_le_log (by positivity : 0 < (↑(2*(x+y)) : ℝ)^2)
    (show (↑(2*(x+y)) : ℝ)^2 ≤ 16*(M:ℝ) by exact_mod_cast hw)
  have hh := Real.log_le_log (by positivity : 0 < (M:ℝ)*(↑(2*(x-y)) : ℝ)^2)
    (show (M:ℝ)*(↑(2*(x-y)) : ℝ)^2 ≤ 16*(↑(q*N):ℝ)^2 by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow] at hh
  have hqN : log (↑(q*N):ℝ) = log q + log N := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  change |log (M:ℝ) - log (↑(q*N):ℝ) + B| ≤ _
  rw [Real.log_mul (by norm_num) (by positivity)]
  norm_num only [Nat.cast_ofNat] at hh hl
  exact abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩

theorem code_bound {q a N : ℕ} (hq : 0<q) (hn : 0<N) (hc : Nat.Coprime q a)
    (S : Finset ℕ) (hS : ∀ x ∈ S, ∃ i < N, x*x = q*i+a) :
    ((S.card:ℝ) - (q.primeFactors.card+1:ℝ)) * (log q)^2 ≤
      (q.primeFactors.card+1:ℝ) * (S.card:ℝ) * (log (16*(N:ℝ)))^2 := by
  classical
  by_cases h : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    simp only [zero_sub,mul_zero,zero_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  let u := S.min' h
  let R := S.max' h
  let D := insert 0 q.primeFactors
  let w (p : ℕ) := if p=0 then shift q N R else weight q p
  let s (p x : ℕ) := if p=0 then (1:ℝ) else phase q u p x
  let L := log (16*(N:ℝ))
  have hz : 0 ∉ q.primeFactors := fun he => (Nat.prime_of_mem_primeFactors he).ne_zero rfl
  have hnz (p : ℕ) (hp : p ∈ q.primeFactors) : p≠0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hw0 : 0 ≤ shift q N R := sub_nonneg.mpr (Real.log_le_log
    (by positivity) (by exact_mod_cast Nat.le_add_right (q*N) (R^2)))
  have hw (p : ℕ) (hp : p ∈ D) : 0 ≤ w p := by
    rcases mem_insert.mp hp with rfl|hp
    · simpa [w] using hw0
    rw [show w p = weight q p from if_neg (hnz p hp)]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ pp q p from pp_pos hp))
  have hs (p : ℕ) (_ : p ∈ D) (x : ℕ) (_ : x ∈ S) : s p x ^ 2 = 1 := by
    unfold s
    split
    · norm_num
    exact unit_sign _ _ _ _
  have roots (x : ℕ) (hx : x ∈ S) : root q a x := by
    obtain ⟨i,_,hi⟩ := hS x hx
    exact ⟨i,hi⟩
  have span (y : ℕ) (hy : y ∈ S) : R*R ≤ y*y+q*N := by
    obtain ⟨i,hi,he⟩ := hS R (max'_mem S h)
    obtain ⟨j,_,hj⟩ := hS y hy
    have := Nat.mul_le_mul_left q hi.le
    omega
  have hp (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hlt : y<x) :
      |dot D w s x y| ≤ L := by
    have he : dot D w s x y =
        shift q N R + dot q.primeFactors (weight q) (phase q u) x y := by
      unfold dot D
      rw [sum_insert hz]
      congr 1
      · simp [w,s]
      exact sum_congr rfl fun p hp => by simp [w,s,hnz p hp]
    rw [he]
    exact center hq hn hlt (le_max' S x hx) (span y hy)
      (estimate hq hc (roots u (min'_mem _ h)) (roots x hx) (roots y hy)
        (min'_le _ _ hx) (min'_le _ _ hy) hlt)
  have hall (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hne : x ≠ y) :
      |dot D w s x y| ≤ L := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [show dot D w s x y = dot D w s y x from
        sum_congr rfl (fun _ _ => mul_right_comm _ _ _)]
      exact hp y hy x hx hlt
    exact hp x hx y hy hlt
  have hb := welch S D w s hw hs L hall
  have hd : (D.card:ℝ) = (q.primeFactors.card:ℝ)+1 := by
    simp [D,hz]
  rw [hd] at hb
  have ht : log q ≤ ∑ j ∈ D, w j := by
    unfold D
    rw [sum_insert hz,← weights hq]
    have he : ∑ j ∈ q.primeFactors, w j = ∑ j ∈ q.primeFactors, weight q j :=
      sum_congr rfl fun j hj => if_neg (hnz j hj)
    rw [he]
    exact le_add_of_nonneg_left (hw _ (mem_insert_self _ _))
  have hlog : 0 ≤ log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from hq))
  have hm : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr h
  change _ ≤ _ * L^2
  by_cases he : (S.card:ℝ) ≤ q.primeFactors.card+1
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _)).trans (by positivity)
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog ht 2)
    (sub_nonneg.mpr (le_of_not_ge he))
  apply hl.trans
  apply le_of_mul_le_mul_left _ hm
  linarith only [hb]

open RudinsConjecture

theorem progression (N q a : ℕ) (hn : 0<N) (hqa : IsNontrivial q a) :
    ((Q N q a:ℝ) - (q.primeFactors.card+1:ℝ)) * (log q)^2 ≤
      (q.primeFactors.card+1:ℝ) * (Q N q a:ℝ) * (log (16*N))^2 := by
  classical
  let T := (range N).filter (fun i => IsSquare (q*i+a))
  let r (i : ℕ) := Nat.sqrt (q*i+a)
  have he (i : ℕ) (hi : i ∈ T) : r i * r i = q*i+a := by
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    unfold r
    rw [hx,Nat.sqrt_eq]
  have hq : 0<q := hqa.1
  have hc : Q N q a = (T.image r).card := by
    have hu : {i : ℕ | i<N ∧ IsSquare (q*i+a)} = (↑T : Set ℕ) := by
      ext i
      simp [T]
    unfold Q
    rw [hu,Set.ncard_coe_finset,card_image_of_injOn]
    intro i hi j hj hij
    change r i = r j at hij
    have hh := he i hi
    rw [hij,he j hj] at hh
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hh.symm)
  rw [hc]
  apply code_bound hq hn hqa.2.2.1
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,mem_range.mp (mem_filter.mp hi).1,he i hi⟩

end
end SquareCode

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R1.H1 :=
  SquareCode.progression
