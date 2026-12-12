import OMAReductions.R_oeis_a108068_R3_H1_R1
namespace FactorialSpacing
open Real

noncomputable def F (n : ℕ) : ℝ := Real.log n.factorial

theorem inc (n : ℕ) : F (n+1) = Real.log (↑n+1) + F n := by
  unfold F
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.log_mul (by positivity)
    (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem lip {z a b : ℝ} (hz : 0 < z) (za : z ≤ a) (ab : a ≤ b) :
    z * (Real.log b - Real.log a) ≤ b-a := by
  have ha := hz.trans_le za
  have hb := ha.trans_le ab
  have u := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at u
  have h := mul_le_mul_of_nonneg_left u ha.le
  rw [mul_sub a (b/a) 1,mul_div_cancel₀ _ ha.ne',mul_one] at h
  exact (mul_le_mul_of_nonneg_right za (sub_nonneg.mpr (Real.log_le_log ha ab))).trans h

theorem bounds (a b : ℕ) (ab : a ≤ b) :
    ((b:ℝ)-a)*Real.log ((a:ℝ)+1) ≤ F b - F a ∧
    F b - F a ≤ ((b:ℝ)-a)*Real.log b := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    have h : (a:ℝ) ≤ b := by exact_mod_cast ab
    have l := Real.log_le_log (by positivity : 0 < (a:ℝ)+1) (by linarith : (a:ℝ)+1 ≤ b+1)
    have u : ((b:ℝ)-a)*Real.log b ≤ ((b:ℝ)-a)*Real.log ((b:ℝ)+1) := by
      by_cases z : b = 0
      · subst b; simp
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
        (sub_nonneg.mpr h)
    rw [inc,Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

theorem spread (z : ℝ) (hz : 0 < z) (a b : ℕ) (ab : a ≤ b) (za : z ≤ a) :
    2*z*(F b-F a-((b:ℝ)-a)*Real.log a) ≤ ((b:ℝ)-a)*((b:ℝ)-a+1) ∧
    2*z*(((b:ℝ)-a)*Real.log b-(F b-F a)) ≤ ((b:ℝ)-a)*((b:ℝ)-a-1) := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    have h : (a:ℝ) ≤ b := by exact_mod_cast ab
    have l := lip hz za (by linarith : (a:ℝ) ≤ b+1)
    have u := lip hz (za.trans h) (by linarith : (b:ℝ) ≤ b+1)
    have v := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)
    rw [inc,Nat.cast_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]


theorem difference {x y r s : ℕ}
    (eq : x.factorial*r.factorial = y.factorial*s.factorial) :
    F x-F y=F s-F r := by
  have E := congrArg (fun m : ℕ => Real.log (m:ℝ)) eq
  have nz (i : ℕ) : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  simp only [Nat.cast_mul,Real.log_mul (nz _) (nz _)] at E
  unfold F
  linarith

theorem longer {x y r s : ℕ} (h : 0 < y) (a : y < x) (b : x < r) (c : r < s)
    (E : F x-F y=F s-F r) : s-r < x-y := by
  have hx : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hr : (x:ℝ) < r := by exact_mod_cast b
  have hs : (r:ℝ) < s := by exact_mod_cast c
  have hlog := Real.log_pos hx
  have cmp := Real.log_lt_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) < r+1)
  have g : ((s:ℝ)-r)*Real.log x < ((x:ℝ)-y)*Real.log x := by
    have := mul_lt_mul_of_pos_left cmp (sub_pos.mpr hs)
    linarith [(bounds y x a.le).2,(bounds r s c.le).1]
  have lt := lt_of_mul_lt_mul_right g hlog.le
  have : s+y < x+r := by exact_mod_cast (show (s:ℝ)+y < x+r by linarith)
  omega

theorem determinant {x y z r s t : ℕ} (a : z < y) (b : y < x) (c : r < s) (d : s < t)
    (p : 0 < z) (q : 1 < s) (E : F x-F y=F s-F r) (G : F y-F z=F t-F s) :
    (x-y)*(t-s) < (y-z)*(s-r) := by
  have hy : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hs : 1 < (s:ℝ) := by exact_mod_cast q
  have lu := Real.log_lt_log hy (by linarith : (y:ℝ) < y+1)
  have lv := Real.log_lt_log (by linarith : 0 < (s:ℝ)) (by linarith : (s:ℝ) < s+1)
  have hxy : 0 < (x:ℝ)-y := sub_pos.mpr (by exact_mod_cast b)
  have hyz : 0 < (y:ℝ)-z := sub_pos.mpr (by exact_mod_cast a)
  have hts : 0 < (t:ℝ)-s := sub_pos.mpr (by exact_mod_cast d)
  have h1 : ((x:ℝ)-y)*Real.log y < ((s:ℝ)-r)*Real.log s := by
    linarith only [E,(bounds y x b.le).1,(bounds r s c.le).2,mul_lt_mul_of_pos_left lu hxy]
  have h2 : ((t:ℝ)-s)*Real.log s < ((y:ℝ)-z)*Real.log y := by
    linarith only [G,(bounds z y a.le).2,(bounds s t d.le).1,mul_lt_mul_of_pos_left lv hts]
  have h3 : ((x:ℝ)-y)*((t:ℝ)-s)*Real.log s < ((y:ℝ)-z)*((s:ℝ)-r)*Real.log s := by
    linarith only [mul_lt_mul_of_pos_left h1 hyz,mul_lt_mul_of_pos_left h2 hxy]
  have m := lt_of_mul_lt_mul_right h3 (Real.log_pos hs).le
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub b.le,Nat.cast_sub d.le,
    Nat.cast_sub a.le,Nat.cast_sub c.le]
  exact m


theorem combine (A B u v z X Y L M : ℝ)
    (pa : 0 < A) (pb : 0 < B) (pu : 1 ≤ u) (pv : 0 < v) (pz : 0 < z)
    (ua : u ≤ A) (vb : v ≤ B) (m : 0 ≤ M) (det : A*v+1 ≤ B*u)
    (c₁ : 2*z*(X-A*L) ≤ A*(A+1)) (c₂ : 2*z*(B*L-Y) ≤ B*(B-1))
    (c₃ : 2*z*(u*M-X) ≤ u*(u-1)) (c₄ : 2*z*(Y-v*M) ≤ v*(v+1)) :
    4*z*M ≤ (A+B)^3 := by
  have du : u*(u-1) ≤ A*(A-1) := by
    nlinarith
  have dv : v*(v+1) ≤ B*(B+1) := by nlinarith
  have d : 2*z*M ≤ 2*z*(B*u-A*v)*M := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ B*u-A*v by linarith) (show 0 ≤ 2*z*M by positivity)
    linarith
  have e : 2*z*(B*u-A*v)*M ≤ 2*A*B*(A+B) := by
    linarith only [mul_le_mul_of_nonneg_left c₁ pb.le, mul_le_mul_of_nonneg_left c₂ pa.le,
      mul_le_mul_of_nonneg_left (c₃.trans du) pb.le,mul_le_mul_of_nonneg_left (c₄.trans dv) pa.le]
  linarith only [d,e,mul_nonneg (sq_nonneg (A-B)) (add_pos pa pb).le]

theorem cubic {x y z r s t : ℕ} (p : 0 < z) (a : z < y) (b : y < x) (h : x < r)
    (c : r < s) (d : s < t)
    (eq : x.factorial*r.factorial = y.factorial*s.factorial)
    (eq' : y.factorial*s.factorial = z.factorial*t.factorial) :
    4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3 := by
  have E := difference eq
  have G := difference eq'
  have l := longer (by omega) b h c E
  have l' := longer p a (by omega) d G
  have D := determinant a b c d p (by omega) E G
  have det : ((x:ℝ)-y)*((t:ℝ)-s)+1 ≤ ((y:ℝ)-z)*((s:ℝ)-r) := by
    have k : (↑((x-y)*(t-s)+1) : ℝ) ≤ ↑((y-z)*(s-r)) := by exact_mod_cast (show (x-y)*(t-s)+1 ≤ (y-z)*(s-r) from D)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub b.le,Nat.cast_sub d.le,
      Nat.cast_sub a.le,Nat.cast_sub c.le] at k
    exact k
  have pz : 0 < (z:ℝ) := by exact_mod_cast p
  have pa : 1 ≤ (s:ℝ)-r := by
    have : (r:ℝ)+1 ≤ s := by exact_mod_cast (show r+1 ≤ s from c)
    linarith
  have pb : 0 < (t:ℝ)-s := sub_pos.mpr (by exact_mod_cast d)
  have ua : (s:ℝ)-r ≤ (x:ℝ)-y := by
    have : (s:ℝ)+y ≤ x+r := by exact_mod_cast (show s+y ≤ x+r by omega)
    linarith
  have vb : (t:ℝ)-s ≤ (y:ℝ)-z := by
    have : (t:ℝ)+z ≤ y+s := by exact_mod_cast (show t+z ≤ y+s by omega)
    linarith
  have s₁ := spread z pz y x b.le (by exact_mod_cast a.le)
  have s₂ := spread z pz z y a.le le_rfl
  have s₃ := spread z pz r s c.le (by exact_mod_cast (show z ≤ r by omega))
  have s₄ := spread z pz s t d.le (by exact_mod_cast (show z ≤ s by omega))
  rw [← E] at s₃
  rw [← G] at s₄
  have result := combine _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) pa pb pz ua vb
    (Real.log_natCast_nonneg s) det s₁.1 s₂.2 s₃.2 s₄.1
  rwa [show (x:ℝ)-y+((y:ℝ)-z)=(x:ℝ)-z by ring] at result


theorem val (n : ℕ) (p : 0 < n) :
    n.factorial.factorization 2 + (Nat.digits 2 n).sum = n ∧
    1 ≤ (Nat.digits 2 n).sum ∧ (Nat.digits 2 n).sum ≤ Nat.log 2 n + 1 := by
  have v := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  rw [show 2-1=1 by decide,one_mul] at v
  have h := Nat.sum_le_ofDigits (Nat.digits 2 n) (by decide : 1 ≤ 2)
  rw [Nat.ofDigits_digits] at h
  have last := Nat.getLast_digit_ne_zero 2 p.ne'
  have one := (Nat.pos_of_ne_zero last).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := 2) |>.mpr p.ne')))
  have upper := List.sum_le_card_nsmul (Nat.digits 2 n) 1
    (fun _ hm => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hm))
  rw [smul_eq_mul,mul_one,Nat.length_digits _ _ (by decide) p.ne'] at upper
  omega

theorem width {x z r t : ℕ} (a : 0 < z) (b : z < x) (c : x < r) (d : r < t)
    (eq : x.factorial*r.factorial=z.factorial*t.factorial) :
    x-z ≤ t-r + Nat.log 2 x + Nat.log 2 r := by
  have v := congrArg (fun m : ℕ => m.factorization 2) eq
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at v
  have := val x (by omega)
  have := val z a
  have := val r (by omega)
  have := val t (by omega)
  omega


theorem adjacent (d u v n c : ℕ)
    (l : d ∣ c*n.ascFactorial u) (r : d ∣ c*(n+u).ascFactorial v) :
    d ∣ c*(u+v-1).factorial := by
  induction u generalizing n v c with
  | zero =>
    simp only [Nat.ascFactorial_zero,mul_one] at l
    exact dvd_mul_of_dvd_left l _
  | succ u outer =>
    induction v generalizing c with
    | zero =>
      simp only [Nat.ascFactorial_zero,mul_one] at r
      exact dvd_mul_of_dvd_left r _
    | succ v inner =>
      have a : d ∣ c*n*(u+v).factorial := by
        apply outer (v+1) (n+1) (c*n)
        · rw [Nat.ascFactorial_succ,← Nat.succ_ascFactorial,← mul_assoc] at l
          exact l
        · rw [show n+1+u=n+(u+1) by omega,mul_right_comm]
          exact dvd_mul_of_dvd_left r _
      have b : d ∣ c*(n+(u+1)+v)*(u+v).factorial := by
        rw [show u+v=(u+1)+v-1 by omega]
        apply inner (c*(n+(u+1)+v))
        · rw [mul_right_comm]
          exact dvd_mul_of_dvd_left l _
        · rw [Nat.ascFactorial_succ,← mul_assoc] at r
          exact r
      have g := Nat.dvd_sub b a
      rw [← Nat.sub_mul,← Nat.mul_sub,show n+(u+1)+v-n=u+v+1 by omega] at g
      rw [show u.succ+v.succ-1=u+v+1 by omega,Nat.factorial_succ,← mul_assoc]
      exact g

theorem block {x y r s : ℕ} (a : y ≤ x) (b : r ≤ s)
    (eq : x.factorial*r.factorial=y.factorial*s.factorial) :
    (y+1).ascFactorial (x-y) = (r+1).ascFactorial (s-r) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos y)
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
  rw [Nat.factorial_mul_ascFactorial,Nat.add_sub_of_le a,mul_assoc,
    mul_comm ((r+1).ascFactorial _),Nat.factorial_mul_ascFactorial,Nat.add_sub_of_le b]
  exact eq

theorem short {x y z r s t : ℕ} (a : z < y) (b : y < x) (c : r < s) (d : s < t)
    (eq : x.factorial*r.factorial = y.factorial*s.factorial)
    (eq' : y.factorial*s.factorial = z.factorial*t.factorial) :
    min (x-y) (y-z) < t-r := by
  let k := min (x-y) (y-z)
  have f := adjacent k.factorial (s-r) (t-s) (r+1) 1
  rw [one_mul,one_mul,one_mul,show r+1+(s-r)=s+1 by omega,show s-r+(t-s)-1=t-r-1 by omega,
    ← block b.le c.le eq,← block a.le d.le eq'] at f
  have g := f ((Nat.factorial_dvd_factorial (min_le_left _ _)).trans
    ((y+1).factorial_dvd_ascFactorial _))
    ((Nat.factorial_dvd_factorial (min_le_right _ _)).trans
    ((z+1).factorial_dvd_ascFactorial _))
  have u := Nat.le_of_dvd (Nat.factorial_pos _) g
  by_contra! h
  have v := Nat.factorial_lt_of_lt (by omega : 0 < t-r-1) (show t-r-1 < k by unfold k; omega)
  omega


theorem low {x y r s : ℕ} (a : y ≤ x) (c : r < s)
    (eq : x.factorial*r.factorial = y.factorial*s.factorial) : r < x^(x-y) := by
  calc
    r < r+1 := Nat.lt_succ_self _
    _ = (r+1)^1 := (pow_one _).symm
    _ ≤ (r+1)^(s-r) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (r+1).ascFactorial (s-r) := Nat.pow_succ_le_ascFactorial _ _
    _ = (y+1).ascFactorial (x-y) := (block a c.le eq).symm
    _ ≤ (y+(x-y))^(x-y) := Nat.ascFactorial_le_pow_add _ _
    _ = x^(x-y) := by rw [Nat.add_sub_of_le a]

theorem log_sq (m : ℕ) : (3*m+4)^2 ≤ 25*2^m := by
  by_cases sm : m < 2
  · interval_cases m <;> decide
  have p := le_of_not_gt sm
  clear sm
  induction m,p using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    nlinarith

theorem finite_width {w g x r : ℕ} (hw : 2 ≤ w) (hg : 2 ≤ g) (hx : 0 < x)
    (hr : 0 < r) (wx : x ≤ w^3)
    (small : r < x^(g-1)) (h : w ≤ g + Nat.log 2 x + Nat.log 2 r) : w < 25*g^2 := by
  let m := Nat.log 2 w
  have p : w < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have xlt : x < 2^((m+1)*3) := by
    rw [pow_mul]
    exact wx.trans_lt (Nat.pow_lt_pow_left p (by decide))
  have rlt : r < 2^((m+1)*3*(g-1)) := by
    rw [pow_mul 2 ((m+1)*3)]
    exact small.trans_le (Nat.pow_le_pow_left xlt.le _)
  have a := Nat.log_lt_of_lt_pow hx.ne' xlt
  have b := Nat.log_lt_of_lt_pow hr.ne' rlt
  have bound : w < g*(3*m+4) := by
    have e : (m+1)*3*(g-1)+(m+1)*3=(m+1)*3*g := by
      rw [← Nat.mul_succ,show (g-1).succ=g by omega]
    nlinarith only [a,b,e,h]
  have z := (log_sq m).trans (Nat.mul_le_mul_left 25 (Nat.pow_log_le_self 2 (show w ≠ 0 by omega)))
  have l : w*w < (25*g^2)*w := by
    calc
      w*w = w^2 := (sq w).symm
      _ < (g*(3*m+4))^2 := Nat.pow_lt_pow_left bound (by decide)
      _ ≤ (25*g^2)*w := by
        rw [mul_pow]
        exact (Nat.mul_le_mul_left _ z).trans_eq (by ring)
  exact lt_of_mul_lt_mul_right l (Nat.zero_le _)

theorem power_bound {x z s : ℕ} (h : z+2 ≤ x) (hs : 2 ≤ s)
    (cub : 4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3) : x ≤ (x-z)^3 := by
  have l : 1/2 ≤ Real.log (s:ℝ) := by
    have m := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at m
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ s by exact_mod_cast hs)
    linarith
  have u : 2*z ≤ (x-z)^3 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub (by omega : z ≤ x)]
    nlinarith
  have v : 2*(x-z) ≤ (x-z)^3 := by
    have a : 2 ≤ (x-z)^2 := by nlinarith [show 2 ≤ x-z by omega]
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ a
  omega


theorem factorial_spacing : ∀ x y z r s t : ℕ, 0 < z → z < y → y < x → x < r → r < s → s < t →
    x.factorial*r.factorial = y.factorial*s.factorial →
    y.factorial*s.factorial = z.factorial*t.factorial →
    s-r < x-y ∧ t-s < y-z ∧ (x-y)*(t-s) < (y-z)*(s-r) ∧
    min (x-y) (y-z) < t-r ∧ 4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3 ∧
    x-z ≤ t-r + Nat.log 2 x + Nat.log 2 r ∧ x-z < 25*(t-r)^2 ∧
    x ≤ (x-z)^3 ∧ r < x^(t-r-1) := by
  intro x y z r s t p a b h c d eq eq'
  have E := difference eq
  have G := difference eq'
  have l := longer (by omega) b h c E
  have l' := longer p a (by omega) d G
  have D := determinant a b c d p (by omega) E G
  have C := cubic p a b h c d eq eq'
  have W := width p (by omega) h (by omega) (eq.trans eq')
  have M := short a b c d eq eq'
  have P := power_bound (by omega) (by omega) C
  have R : r < x^(t-r-1) := by
    rcases lt_or_ge (x-y) (t-r) with L|L
    · exact (low b.le c eq).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    · have h₁ := low a.le d eq'
      have h₂ := Nat.pow_le_pow_left b.le (y-z)
      exact ((c.trans h₁).trans_le h₂).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have N := finite_width (by omega) (by omega) (by omega) (by omega) P R W
  exact ⟨l,l',D,M,C,W,N,P,R⟩


def mulRun (x n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun y _ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k _ => (y+1).ascFactorial k) (n+1)) (x+1)

def seek (u v P Q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, l, h =>
    if h < l then true else
    let m := (l+h)/2
    let p := mulRun m u
    if p < P then seek u v P Q n (m+1) h
    else if P < p then seek u v P Q n l (m-1)
    else decide (mulRun (m+u) v ≠ Q)

def scan (u v A B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, l, h =>
    let P := mulRun (h+B) A
    let Q := mulRun l B
    if P^v * (l+7)^(u*v) < Q^u * l^(u*v) then true
    else if l = h then
      if u = 1 then decide (mulRun P v ≠ Q)
      else if v = 1 then decide (mulRun (Q-1-u) u ≠ P)
      else seek u v P Q 190 1 (min P (1225^18))
    else scan u v A B n l ((l+h)/2) && scan u v A B n ((l+h)/2+1) h

def valid (u v A B : ℕ) :=
  if u+v ≤ 7 ∧ u < A ∧ v < B ∧ A*v < B*u ∧ min A B < u+v then
    scan u v A B 33 1 (1225^3)
  else true


def portion (u v A : ℕ) :=
  (List.range (if A < u+v then 200 else 6)).all fun b => valid u v A (b+1)

def row (u v : ℕ) :=
  (List.range 36).all fun a => portion u v (a+1)

def tested := (List.range 6).all fun i => (List.range 6).all fun j => row (i+1) (j+1)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_1_1 : row 1 1 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_1_2 : row 1 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_1_3 : row 1 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_4_2 : portion 1 4 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_4_3 : portion 1 4 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_4_4 : portion 1 4 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_1_4 : ((List.range 36).all fun a => if 1 < a+1 ∧ a+1 < 5 then true else portion 1 4 (a+1)) = true := by decide +kernel
theorem test_1_4 : row 1 4 = true := by
  have t := rem_1_4
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 1 ≤ a := by omega
    have r : a ≤ 3 := by omega
    interval_cases a
    · exact part_1_4_2
    · exact part_1_4_3
    · exact part_1_4_4
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_5_2 : portion 1 5 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_5_3 : portion 1 5 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_5_4 : portion 1 5 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_5_5 : portion 1 5 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_1_5 : ((List.range 36).all fun a => if 1 < a+1 ∧ a+1 < 6 then true else portion 1 5 (a+1)) = true := by decide +kernel
theorem test_1_5 : row 1 5 = true := by
  have t := rem_1_5
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 1 ≤ a := by omega
    have r : a ≤ 4 := by omega
    interval_cases a
    · exact part_1_5_2
    · exact part_1_5_3
    · exact part_1_5_4
    · exact part_1_5_5
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_6_2 : portion 1 6 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_6_3 : portion 1 6 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_6_4 : portion 1 6 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_6_5 : portion 1 6 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_1_6_6 : portion 1 6 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_1_6 : ((List.range 36).all fun a => if 1 < a+1 ∧ a+1 < 7 then true else portion 1 6 (a+1)) = true := by decide +kernel
theorem test_1_6 : row 1 6 = true := by
  have t := rem_1_6
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 1 ≤ a := by omega
    have r : a ≤ 5 := by omega
    interval_cases a
    · exact part_1_6_2
    · exact part_1_6_3
    · exact part_1_6_4
    · exact part_1_6_5
    · exact part_1_6_6
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_2_1 : row 2 1 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_2_2 : row 2 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_2_3 : row 2 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_4_3 : portion 2 4 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_4_4 : portion 2 4 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_4_5 : portion 2 4 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_2_4 : ((List.range 36).all fun a => if 2 < a+1 ∧ a+1 < 6 then true else portion 2 4 (a+1)) = true := by decide +kernel
theorem test_2_4 : row 2 4 = true := by
  have t := rem_2_4
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 2 ≤ a := by omega
    have r : a ≤ 4 := by omega
    interval_cases a
    · exact part_2_4_3
    · exact part_2_4_4
    · exact part_2_4_5
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_5_3 : portion 2 5 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_5_4 : portion 2 5 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_5_5 : portion 2 5 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_2_5_6 : portion 2 5 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_2_5 : ((List.range 36).all fun a => if 2 < a+1 ∧ a+1 < 7 then true else portion 2 5 (a+1)) = true := by decide +kernel
theorem test_2_5 : row 2 5 = true := by
  have t := rem_2_5
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 2 ≤ a := by omega
    have r : a ≤ 5 := by omega
    interval_cases a
    · exact part_2_5_3
    · exact part_2_5_4
    · exact part_2_5_5
    · exact part_2_5_6
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_3_1 : row 3 1 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_3_2 : row 3 2 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_3_3_4 : portion 3 3 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_3_3_5 : portion 3 3 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_3_3 : ((List.range 36).all fun a => if 3 < a+1 ∧ a+1 < 6 then true else portion 3 3 (a+1)) = true := by decide +kernel
theorem test_3_3 : row 3 3 = true := by
  have t := rem_3_3
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 3 ≤ a := by omega
    have r : a ≤ 4 := by omega
    interval_cases a
    · exact part_3_3_4
    · exact part_3_3_5
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_3_4_4 : portion 3 4 4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_3_4_5 : portion 3 4 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_3_4_6 : portion 3 4 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_3_4 : ((List.range 36).all fun a => if 3 < a+1 ∧ a+1 < 7 then true else portion 3 4 (a+1)) = true := by decide +kernel
theorem test_3_4 : row 3 4 = true := by
  have t := rem_3_4
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 3 ≤ a := by omega
    have r : a ≤ 5 := by omega
    interval_cases a
    · exact part_3_4_4
    · exact part_3_4_5
    · exact part_3_4_6
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem test_4_1 : row 4 1 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_4_2_5 : portion 4 2 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_4_2 : ((List.range 36).all fun a => if 4 < a+1 ∧ a+1 < 6 then true else portion 4 2 (a+1)) = true := by decide +kernel
theorem test_4_2 : row 4 2 = true := by
  have t := rem_4_2
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 4 ≤ a := by omega
    have r : a ≤ 4 := by omega
    interval_cases a
    · exact part_4_2_5
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_4_3_5 : portion 4 3 5 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_4_3_6 : portion 4 3 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_4_3 : ((List.range 36).all fun a => if 4 < a+1 ∧ a+1 < 7 then true else portion 4 3 (a+1)) = true := by decide +kernel
theorem test_4_3 : row 4 3 = true := by
  have t := rem_4_3
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 4 ≤ a := by omega
    have r : a ≤ 5 := by omega
    interval_cases a
    · exact part_4_3_5
    · exact part_4_3_6
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_5_1 : ((List.range 36).all fun a => if 5 < a+1 ∧ a+1 < 6 then true else portion 5 1 (a+1)) = true := by decide +kernel
theorem test_5_1 : row 5 1 = true := by
  have t := rem_5_1
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · omega
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem part_5_2_6 : portion 5 2 6 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_5_2 : ((List.range 36).all fun a => if 5 < a+1 ∧ a+1 < 7 then true else portion 5 2 (a+1)) = true := by decide +kernel
theorem test_5_2 : row 5 2 = true := by
  have t := rem_5_2
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · have l : 5 ≤ a := by omega
    have r : a ≤ 5 := by omega
    interval_cases a
    · exact part_5_2_6
  · exact h
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem rem_6_1 : ((List.range 36).all fun a => if 6 < a+1 ∧ a+1 < 7 then true else portion 6 1 (a+1)) = true := by decide +kernel
theorem test_6_1 : row 6 1 = true := by
  have t := rem_6_1
  rw [row,List.all_eq_true]
  rw [List.all_eq_true] at t
  intro a ha
  have h := t a ha
  split at h
  · omega
  · exact h
theorem passed : tested = true := by
  simp only [tested,List.all_eq_true,List.mem_range]
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact test_1_1
  · exact test_1_2
  · exact test_1_3
  · exact test_1_4
  · exact test_1_5
  · exact test_1_6
  · exact test_2_1
  · exact test_2_2
  · exact test_2_3
  · exact test_2_4
  · exact test_2_5
  · decide +kernel
  · exact test_3_1
  · exact test_3_2
  · exact test_3_3
  · exact test_3_4
  · decide +kernel
  · decide +kernel
  · exact test_4_1
  · exact test_4_2
  · exact test_4_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact test_5_1
  · exact test_5_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact test_6_1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem run_eq (x n : ℕ) : mulRun x n = (x+1).ascFactorial n := by rfl

theorem mono (n : ℕ) {x y : ℕ} (h : x ≤ y) : mulRun x n ≤ mulRun y n :=
  Nat.ascFactorial_le n (by omega : x+1 ≤ y+1)

theorem strict {n x y : ℕ} (p : 0 < n) (h : x < y) : mulRun x n < mulRun y n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [run_eq,run_eq]
  rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  exact (Nat.mul_lt_mul_of_pos_right (show x+1+k < y+1+k by omega)
    (Nat.ascFactorial_pos _ _)).trans_le (Nat.mul_le_mul_left _ (mono _ h.le))

theorem seek_ok {u v r P Q : ℕ} (p : 0 < u)
    (left : mulRun r u = P) (right : mulRun (r+u) v = Q) (n l h : ℕ)
    (a : l ≤ r) (b : r ≤ h) (good : seek u v P Q n l h = true) : False := by
  induction n generalizing l h with
  | zero => simp [seek] at good
  | succ n ih =>
    rw [seek,if_neg (by omega : ¬ h < l)] at good
    dsimp only at good
    split at good
    · rename_i cmp
      have m : (l+h)/2 < r := by
        by_contra! e
        have := mono u e
        omega
      exact ih _ _ (by omega) b good
    · split at good
      · rename_i cmp
        have m : r < (l+h)/2 := by
          by_contra! e
          have := mono u e
          omega
        exact ih _ _ a (by omega) good
      · have m : (l+h)/2 = r := by
          rcases lt_trichotomy ((l+h)/2) r with g|g|g
          · have := strict p g
            omega
          · exact g
          · have := strict p g
            omega
        rw [m,right] at good
        simp at good


theorem scale {u v r l : ℕ} (size : u+v ≤ 7) (m : l ≤ r) :
    mulRun (r+u) v ^u * l^(u*v) ≤ mulRun r u ^v * (l+7)^(u*v) := by
  have a : mulRun (r+u) v ≤ (r+u+v)^v := Nat.ascFactorial_le_pow_add _ _
  have b : (r+1)^u ≤ mulRun r u := Nat.pow_succ_le_ascFactorial _ _
  have c : (r+u+v)*l ≤ (r+1)*(l+7) := by nlinarith
  calc
    _ ≤ ((r+u+v)^v)^u * l^(u*v) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a _)
    _ = ((r+u+v)*l)^(u*v) := by rw [← pow_mul,mul_comm v u,mul_pow]
    _ ≤ ((r+1)*(l+7))^(u*v) := Nat.pow_le_pow_left c _
    _ = ((r+1)^u)^v * (l+7)^(u*v) := by rw [mul_pow,pow_mul (r+1)]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b _)

theorem scan_ok {u v A B r z : ℕ} (p : 0 < u) (size : u+v ≤ 7) (zr : z < r)
    (bound : r ≤ 1225^18) (left : mulRun r u = mulRun (z+B) A)
    (right : mulRun (r+u) v = mulRun z B) (n l h : ℕ) (a : l ≤ z) (b : z ≤ h)
    (good : scan u v A B n l h = true) : False := by
  induction n generalizing l h with
  | zero => simp [scan] at good
  | succ n ih =>
    rw [scan] at good
    split at good
    · rename_i cmp
      have m := scale size (a.trans zr.le)
      rw [left,right] at m
      have lo := Nat.mul_le_mul_right (l^(u*v)) (Nat.pow_le_pow_left (mono B a) u)
      have hi := Nat.mul_le_mul_right ((l+7)^(u*v))
        (Nat.pow_le_pow_left (mono A (Nat.add_le_add_right b B)) v)
      exact cmp.not_ge (lo.trans (m.trans hi))
    · split at good
      · have al : l=z := by omega
        have bh : h=z := by omega
        rw [al,bh] at good
        split at good
        · rename_i one
          subst u
          rw [← left,← right] at good
          simp [run_eq,Nat.ascFactorial_succ] at good
        · split at good
          · rename_i one
            subst v
            rw [← left,← right,show mulRun (r+u) 1 = r+u+1 by simp [run_eq,Nat.ascFactorial_succ],
              show r+u+1-1-u = r by omega] at good
            simp at good
          have rp : r ≤ mulRun r u :=
            (Nat.le_succ r).trans ((Nat.le_self_pow (by omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
          exact seek_ok p left right _ _ _ (by omega) (le_min (rp.trans_eq left) bound) good
      · have pair := Bool.and_eq_true_iff.mp good
        rcases le_or_gt z ((l+h)/2) with e|e
        · exact ih _ _ a e pair.1
        · exact ih _ _ e b pair.2


theorem exclude {u v A B r z : ℕ} (p : 0 < u) (q : 0 < v) (size : u+v ≤ 7)
    (ua : u < A) (vb : v < B) (det : A*v < B*u) (shorter : min A B < u+v)
    (pz : 0 < z) (zr : z < r) (bz : z ≤ 1225^3) (br : r ≤ 1225^18)
    (left : mulRun r u = mulRun (z+B) A) (right : mulRun (r+u) v = mulRun z B)
    (table : tested = true) : False := by
  have ba : A ≤ 36 := by
    by_cases h : A < u+v
    · omega
    have a := Nat.le_mul_of_pos_right A q
    have b := Nat.mul_le_mul (show B ≤ 6 by omega) (show u ≤ 6 by omega)
    omega
  have bb : B ≤ 200 := by
    by_contra! h
    have large : (1225^18+7)^6 < Nat.factorial 200 := by decide +kernel
    have le : Nat.factorial 200 ≤ mulRun z B :=
      (Nat.factorial_le (show 200 ≤ B by omega)).trans
        (Nat.le_of_dvd (Nat.ascFactorial_pos _ _) ((z+1).factorial_dvd_ascFactorial _))
    rw [← right] at le
    have g : mulRun (r+u) v ≤ (r+u+v)^v := Nat.ascFactorial_le_pow_add _ _
    have i := Nat.pow_le_pow_left (show r+u+v ≤ 1225^18+7 by omega) v
    have j := Nat.pow_le_pow_right (by decide : 0 < 1225^18+7) (show v ≤ 6 by omega)
    exact large.not_ge (le.trans (g.trans (i.trans j)))
  unfold tested row portion at table
  simp only [List.all_eq_true,List.mem_range] at table
  have h0 := table (u-1) (by omega) (v-1) (by omega) (A-1) (by omega)
  rw [Nat.sub_add_cancel p,Nat.sub_add_cancel q,Nat.sub_add_cancel (by omega : 1 ≤ A)] at h0
  have h := h0 (B-1) (by split <;> omega)
  rw [
    Nat.sub_add_cancel (by omega : 1 ≤ B),valid,if_pos ⟨size,ua,vb,det,shorter⟩] at h
  exact scan_ok p size zr br left right _ _ _ pz bz h


theorem span_bound (table : tested = true) : ∀ x y z r s t : ℕ, 0 < z → z < y → y < x → x < r → r < s → s < t →
    x.factorial*r.factorial = y.factorial*s.factorial →
    y.factorial*s.factorial = z.factorial*t.factorial →
    s-r < x-y ∧ t-s < y-z ∧ (x-y)*(t-s) < (y-z)*(s-r) ∧
    min (x-y) (y-z) < t-r ∧ 4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3 ∧
    x-z ≤ t-r + Nat.log 2 x + Nat.log 2 r ∧ x-z < 25*(t-r)^2 ∧
    x ≤ (x-z)^3 ∧ r < x^(t-r-1) ∧ 8 ≤ t-r := by
  intro x y z r s t p a b h c d eq eq'
  obtain ⟨l,l',D,M,C,W,N,P,R⟩ := factorial_spacing x y z r s t p a b h c d eq eq'
  refine ⟨l,l',D,M,C,W,N,P,R,?_⟩
  by_contra! e
  have g : (t-r)^2 ≤ 7^2 := Nat.pow_le_pow_left (by omega) _
  have bound := P.trans (Nat.pow_le_pow_left (show x-z ≤ 1225 by omega) 3)
  have br : r ≤ 1225^18 := by
    have le := Nat.pow_le_pow_right (show 0 < x by omega) (show t-r-1 ≤ 6 by omega)
    exact R.le.trans (le.trans (Nat.pow_le_pow_left bound 6))
  have block1 := block b.le c.le eq
  have block2 := block a.le d.le eq'
  apply exclude (u:=s-r) (v:=t-s) (A:=x-y) (B:=y-z) (r:=r) (z:=z)
    (by omega) (by omega) (by omega) l l' D (by omega) p (by omega) (by omega) br _ _ table
  · rw [Nat.add_sub_of_le a.le]
    exact block1.symm
  · rw [Nat.add_sub_of_le c.le]
    exact block2.symm

end FactorialSpacing

theorem OMA.solution : OMA.R_oeis_a108068_R3_H1_R1.H1 := by
  exact FactorialSpacing.span_bound FactorialSpacing.passed

