import OMAReductions.R_oeis_a225053_R1_H3_R1

/-! Binary splitting for the Taylor polynomial on successively smaller dyadic
blocks. Each product is rounded at a fixed scale. Staged natural-number
equalities let the kernel check and reuse each bound independently. -/
namespace ExpBurst
def bit (k : ℕ) := (1:ℕ) <<< k

def sqPow (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => let u := sqPow a k; u*u

def block (a s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i+1, i+1)
  | k+1, i =>
    let n := bit k
    let l := block a s k i
    let r := block a s k (i+n)
    (l.1*r.1, ((l.2*r.1) <<< (s*n)) + sqPow a k*r.2)

def single (a b k : ℕ) : ℕ :=
  let v := block a (2*b) (k+1) 0
  (v.2 >>> (b*bit (k+1)-2*b)) / v.1

def burst : ℕ → ℕ → ℕ → ℕ
  | 0, b, _ => bit b
  | k+1, b, x =>
    let N := b*bit (k+1)
    let L := N-2*b
    let top := x >>> L
    let bot := x % bit L
    if x=0 then bit N else (single top b k * burst k (2*b) bot) >>> N

def iter (N δ : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => iter N δ k (((x*x) >>> N)+δ)

def base := 337
def depth := 14
def N := base * bit depth
def scale := bit N
def squarings := base + 23

def advance (v : ℕ × ℕ) : ℕ × ℕ :=
  let mid := burst depth base (v.1 >>> squarings)
  let e := 16^(depth+1)+9*(v.2-v.1+2)
  (iter N 0 squarings mid, iter N 1 squarings (mid+e))

def towers : ℕ → ℕ × ℕ
  | 0 => (scale,scale)
  | k+1 => advance (towers k)


open Finset
theorem bit_eq (k : ℕ) : bit k = 2^k := by simp [bit,Nat.shiftLeft_eq]
theorem bit_next (k : ℕ) : bit (k+1) = bit k + bit k := by
  simp only [bit_eq,pow_succ]; omega
theorem bit_pos (k : ℕ) : 0 < bit k := by rw [bit_eq]; positivity
theorem sqPow_eq (x k : ℕ) : sqPow x k = x ^ bit k := by
  induction k with
  | zero => simp [sqPow,bit_eq]
  | succ k ih => rw [bit_next,pow_add,sqPow,ih]

theorem den (a s k i : ℕ) :
    i.factorial * (block a s k i).1 = (i+bit k).factorial := by
  induction k generalizing i with
  | zero => rw [block,bit_eq,pow_zero,Nat.factorial_succ,mul_comm]
  | succ k ih =>
    rw [block,bit_next]
    change i.factorial * ((block a s k i).1 * (block a s k (i+bit k)).1) = _
    rw [← mul_assoc,ih,ih,add_assoc]

noncomputable def poly (x : ℝ) (i n : ℕ) := ∑ j ∈ range n, x^j/((i+j).factorial:ℝ)

theorem twice (x : ℝ) (i n : ℕ) :
    poly x i (n+n) = poly x i n + x^n * poly x (i+n) n := by
  unfold poly
  rw [sum_range_add,mul_sum]
  simp only [← add_assoc,pow_add,mul_div_assoc]

theorem num (a s k i : ℕ) :
    ((block a s k i).2:ℝ) * (2:ℝ)^s =
    ((i+bit k).factorial:ℝ) * ((2:ℝ)^s)^bit k * poly (a/(2:ℝ)^s) i (bit k) := by
  induction k generalizing i with
  | zero =>
    simp [block,bit_eq,poly,Nat.factorial_succ]
    have p : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
  | succ k ih =>
    let n := bit k
    have d : ((i+n).factorial:ℝ)*(block a s k (i+n)).1 = ((i+n+n).factorial:ℝ) := by
      exact_mod_cast den a s k (i+n)
    have l := ih i
    have r := ih (i+n)
    rw [block,bit_next,twice]
    simp only [Nat.shiftLeft_eq,sqPow_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,pow_mul (2:ℝ) s]
    rw [← add_assoc i (bit k) (bit k),pow_add ((2:ℝ)^s),div_pow]
    have nz : ((2:ℝ)^s)^n ≠ 0 := by positivity
    rw [add_mul, mul_add]
    congr 1
    · rw [← d]
      linear_combination ((block a s k (i+n)).1:ℝ)*((2:ℝ)^s)^n*l
    · rw [show (a:ℝ)^n * (block a s k (i+n)).2 * (2:ℝ)^s =
          (a:ℝ)^n * ((block a s k (i+n)).2 * (2:ℝ)^s) by ring,r]
      field_simp
      ring


theorem rounds (m d : ℕ) (p : 0 < d) {x : ℝ} (e : (m:ℝ) = d*x) :
    (↑(m/d) : ℝ) ≤ x ∧ x ≤ (↑(m/d) : ℝ)+1 := by
  have a : (d:ℝ)*↑(m/d) ≤ m := by exact_mod_cast Nat.mul_div_le m d
  have b : (m:ℝ) ≤ d*(↑(m/d)+1 : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ m p).le
  rw [e] at a b
  exact ⟨le_of_mul_le_mul_left a (by positivity),le_of_mul_le_mul_left b (by positivity)⟩

theorem single_floor (a b k : ℕ) :
    let n := bit (k+1)
    let S := (2:ℝ)^(b*n)
    let x := (a:ℝ) / 2^(2*b)
    (single a b k:ℝ) ≤ S*poly x 0 n ∧ S*poly x 0 n ≤ (single a b k:ℝ)+1 := by
  intro n S x
  have d := den a (2*b) (k+1) 0
  rw [Nat.factorial_zero,one_mul,zero_add] at d
  rw [single]
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,d]
  apply rounds _ _ (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  have g := num a (2*b) (k+1) 0
  rw [zero_add,← pow_mul] at g
  have ln : 2 ≤ n := by
    unfold n
    rw [bit_next]
    have := bit_pos k
    omega
  have l := Nat.mul_le_mul_right b ln
  rw [mul_comm n b] at l
  have sub := Nat.sub_add_cancel l
  have pow : (2:ℝ)^(2*b*n) = 2^(b*n-2*b)*2^(b*n)*2^(2*b) := by
    rw [← pow_add,← pow_add,show 2*b*n=b*n-2*b+b*n+2*b by nlinarith]
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^(2*b) ≠ 0)
  rw [g]
  push_cast
  show ((n.factorial:ℝ) * 2^(2*b*n) * poly x 0 n) = _
  rw [pow]
  unfold S
  ring

theorem approx_exp (x : ℝ) (b n : ℕ) (lo : 0 ≤ x) (hi : x*2^b ≤ 1) (p : 0 < n) :
    (2:ℝ)^(b*n)*poly x 0 n ≤ 2^(b*n)*Real.exp x ∧
    (2:ℝ)^(b*n)*Real.exp x ≤ 2^(b*n)*poly x 0 n + 2 := by
  have small : x ≤ 1 :=
    (le_mul_of_one_le_right lo (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hi
  unfold poly
  simp only [zero_add]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg lo n) (by positivity)
  have byp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from p)
  have pf : (1:ℝ) ≤ n.factorial := by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  have h : (2:ℝ)^(b*n)*x^n ≤ 1 := by
    rw [pow_mul,← mul_pow,mul_comm]
    exact pow_le_one₀ (by positivity) hi
  have t := mul_le_mul_of_nonneg_left (Real.exp_bound' lo small p) (by positivity : 0 ≤ (2:ℝ)^(b*n))
  rw [mul_add,← mul_div_assoc,← mul_assoc] at t
  apply t.trans
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have l := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)+1)
  nlinarith


def close (S u : ℕ) (x E : ℝ) : Prop :=
  (u:ℝ) ≤ S*Real.exp x ∧ (S:ℝ)*Real.exp x ≤ u+E

theorem clip {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ 3 :=
  (Real.exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])

theorem combine {u v s : ℕ} {x y E : ℝ} (a : close (bit s) u x 3)
    (b : close (bit s) v y E) (l : x ≤ 1) (r : y ≤ 1) (pe : 1 ≤ E) :
    close (bit s) ((u*v) >>> s) (x+y) (E*16) := by
  let S := (bit s:ℝ)
  let t := (↑((u*v) >>> s):ℝ)
  have ps : 0 < S := by unfold S; exact_mod_cast bit_pos s
  have dt : t*S ≤ (u:ℝ)*v ∧ (u:ℝ)*v ≤ (t+1)*S := by
    unfold t S
    rw [Nat.shiftRight_eq_div_pow,bit_eq,mul_comm (↑(u*v/2^s):ℝ),mul_comm (_+1:ℝ)]
    constructor
    · exact_mod_cast Nat.mul_div_le (u*v) (2^s)
    · exact_mod_cast (Nat.lt_mul_div_succ (u*v) (by positivity : 0 < 2^s)).le
  obtain ⟨hl,hu⟩ := a
  obtain ⟨gl,gu⟩ := b
  change (u:ℝ) ≤ S*Real.exp x at hl
  change S*Real.exp x ≤ u+3 at hu
  change (v:ℝ) ≤ S*Real.exp y at gl
  change S*Real.exp y ≤ v+E at gu
  unfold close
  rw [Real.exp_add]
  constructor
  · apply le_of_mul_le_mul_right _ ps
    exact (dt.1.trans (mul_le_mul hl gl (by positivity) (by positivity))).trans_eq
      (by change S * Real.exp x * (S*Real.exp y) = S*(Real.exp x * Real.exp y)*S; ring)
  · have i : (u:ℝ) ≤ S*3 := hl.trans (mul_le_mul_of_nonneg_left (clip l) ps.le)
    have one := mul_le_mul_of_nonneg_right hu (show 0 ≤ S*Real.exp y by positivity)
    have two := mul_le_mul_of_nonneg_left gu (Nat.cast_nonneg u)
    have three := mul_le_mul_of_nonneg_left (clip r) ps.le
    have four := mul_le_mul_of_nonneg_right i (show 0 ≤ E by linarith)
    change S*(Real.exp x*Real.exp y) ≤ t+E*16
    apply le_of_mul_le_mul_right _ ps
    linarith only [ps,one,two,three,four,dt.2,mul_le_mul_of_nonneg_right pe ps.le]

theorem single_ok (a b k : ℕ) (u : a ≤ bit b) :
    close (bit (b*bit (k+1))) (single a b k) (a / (2:ℝ)^(2*b)) 3 := by
  have h : (a:ℝ) / 2^(2*b) * 2^b ≤ 1 := by
    rw [two_mul,pow_add,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    rw [bit_eq] at u
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)
  have g := approx_exp _ b (bit (k+1)) (by positivity) h (bit_pos _)
  have l := single_floor a b k
  unfold close
  rw [bit_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨l.1.trans g.1,by linarith [g.2,l.2]⟩


theorem scale_pos (s : ℕ) : (0:ℝ) < bit s := by exact_mod_cast bit_pos s

theorem burst_ok (k b x : ℕ) (h : x * bit b ≤ bit (b*bit k)) :
    close (bit (b*bit k)) (burst k b x) ((x:ℝ)/bit (b*bit k)) (16^(k+1)) := by
  induction k generalizing b x with
  | zero =>
    simp only [bit_eq 0,pow_zero,mul_one] at h ⊢
    have p := scale_pos b
    have hx : (x:ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_mul_le_mul_right (by simpa using h : x*bit b ≤ 1*bit b) (bit_pos b)
    have j : (x:ℝ)/bit b ≤ 1 := (div_le_one p).mpr (hx.trans (by exact_mod_cast bit_pos b))
    have z := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg (by positivity : 0 ≤ (x:ℝ)/bit b)]; exact j)
    rw [abs_of_nonneg (by positivity : 0 ≤ (x:ℝ)/bit b)] at z
    have t := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) z) p.le
    rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_div_cancel₀ _ p.ne'] at t
    rw [burst]
    constructor
    · exact le_mul_of_one_le_right p.le (Real.one_le_exp (by positivity))
    · norm_num
      linarith
  | succ k ih =>
    let s := b*bit (k+1)
    let L := s-2*b
    have e : L+2*b=s := by
      apply Nat.sub_add_cancel
      unfold s
      rw [bit_next,mul_add]
      have m := Nat.mul_le_mul_left b (bit_pos k)
      omega
    by_cases z : x=0
    · simp [z,burst,close]
    let a := x >>> L
    let r := x % bit L
    have pat : bit s = bit L * bit (2*b) := by rw [← e,bit_eq,pow_add,bit_eq,bit_eq]
    have ha : a ≤ bit b := by
      change x >>> L ≤ _
      rw [Nat.shiftRight_eq_div_pow,← bit_eq]
      apply Nat.div_le_of_le_mul
      apply Nat.le_of_mul_le_mul_right _ (bit_pos b)
      change x*bit b ≤ bit s at h
      rw [pat,two_mul,bit_eq (b+b),pow_add,← bit_eq] at h
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    have hr := Nat.mod_lt x (bit_pos L)
    have hb : r * bit (2*b) ≤ bit s := pat.symm ▸ (Nat.mul_le_mul_right _ hr.le)
    have B := ih (2*b) r (by rw [show 2*b*bit k=s by unfold s; rw [bit_next]; ring]; exact hb)
    rw [show 2*b*bit k=s by unfold s; rw [bit_next]; ring] at B
    have ha' : (a:ℝ) / 2^(2*b) ≤ 1 := by
      rw [div_le_one (by positivity)]
      rw [bit_eq] at ha
      exact_mod_cast ha.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤2*b))
    have hr' : (r:ℝ) / bit s ≤ 1 := (div_le_one (scale_pos s)).mpr (by
      exact_mod_cast (Nat.le_mul_of_pos_right r (bit_pos (2*b))).trans hb)
    have X : (x:ℝ)/bit s = a / (2:ℝ)^(2*b) + r / (bit s:ℝ) := by
      have m : (r:ℝ) + bit L*(a:ℝ) = x := by
        unfold a r
        rw [Nat.shiftRight_eq_div_pow,← bit_eq]
        exact_mod_cast Nat.mod_add_div x (bit L)
      rw [pat,Nat.cast_mul,bit_eq (2*b),Nat.cast_pow,Nat.cast_ofNat]
      have p := scale_pos L
      field_simp
      linarith
    rw [burst,if_neg z,pow_succ (16:ℝ) (k+1)]
    change close (bit s) ((single a b k * burst k (2*b) r) >>> s) ((x:ℝ)/bit s) _
    rw [X]
    exact combine (single_ok a b k ha) B ha' hr' (one_le_pow₀ (by norm_num))


theorem iterate (s k u v : ℕ) (z : ℝ)
    (hu : (u : ℝ) ≤ bit s*z) (hv : (bit s : ℝ)*z ≤ v) :
    (iter s 0 k u : ℝ) ≤ bit s*z^(2^k) ∧ (bit s : ℝ)*z^(2^k) ≤ iter s 1 k v := by
  have mp := scale_pos s
  induction k generalizing u v z with
  | zero => simpa [iter] using And.intro hu hv
  | succ k ih =>
    rw [iter,iter,pow_succ' (2:ℕ) k,pow_mul,Nat.add_zero]
    simp only [Nat.shiftRight_eq_div_pow,← bit_eq s]
    apply ih
    · apply le_of_mul_le_mul_left _ mp
      have hh : (bit s : ℝ)*↑(u*u/bit s) ≤ (u : ℝ)*u := by exact_mod_cast Nat.mul_div_le (u*u) (bit s)
      nlinarith only [hh,mul_self_le_mul_self (show (0:ℝ) ≤ u by positivity) hu]
    · apply le_of_mul_le_mul_left _ mp
      have hh : (v : ℝ)*v ≤ (bit s : ℝ)*↑(v*v/bit s+1) := by
        exact_mod_cast (Nat.lt_mul_div_succ (v*v) (bit_pos s)).le
      have hz := le_trans (show (0:ℝ) ≤ u by positivity) hu
      nlinarith only [hh,mul_self_le_mul_self hz hv]

theorem wiggle {S u : ℕ} {a b E D : ℝ} (p : 0 < (S:ℝ))
    (h : close S u a E) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) (g : S*(b-a) ≤ D) :
    close S u b (E+9*D) := by
  have ea := clip (ab.trans hb)
  have f := Real.abs_exp_sub_one_le (show |b-a| ≤ 1 by rw [abs_of_nonneg (by linarith : 0 ≤ b-a)]; linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ b-a)] at f
  have j := mul_le_mul_of_nonneg_left ((le_abs_self _).trans f) (Real.exp_pos a).le
  have d := mul_le_mul_of_nonneg_right ea (show 0 ≤ 2*(b-a) by linarith)
  rw [mul_sub,mul_one,← Real.exp_add,add_sub_cancel] at j
  have m := mul_le_mul_of_nonneg_left (j.trans d) p.le
  have n := mul_nonneg p.le (sub_nonneg.mpr ab)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ab) p.le),by linarith [h.2]⟩


set_option maxHeartbeats 600000 in
theorem correct (k b t u v : ℕ) (x : ℝ)
    (hu : (u:ℝ) ≤ bit (b*bit k)*x) (hv : (bit (b*bit k):ℝ)*x ≤ v)
    (cap : v ≤ bit t * bit (b*bit k)) :
    let s := b*bit k
    let j := b+t
    let m := burst k b (u >>> j)
    let e := 16^(k+1)+9*(v-u+2)
    (iter s 0 j m:ℝ) ≤ bit s*Real.exp x ∧
      (bit s:ℝ)*Real.exp x ≤ iter s 1 j (m+e) := by
  intro s j m e
  have ps := scale_pos s
  have pj := scale_pos j
  have uv : u ≤ v := by exact_mod_cast hu.trans hv
  have p1 : 1 ≤ (bit j:ℝ) := by exact_mod_cast bit_pos j
  have bd : bit j = bit t * bit b := by rw [show j=t+b by unfold j;omega,bit_eq,pow_add,bit_eq,bit_eq]
  let w := u >>> j
  have fl : w * bit j ≤ u ∧ u ≤ (w+1)*bit j := by
    unfold w
    rw [Nat.shiftRight_eq_div_pow,← bit_eq j,mul_comm,mul_comm (_+1)]
    exact ⟨Nat.mul_div_le _ _,(Nat.lt_mul_div_succ _ (bit_pos j)).le⟩
  have small : w * bit b ≤ bit s := by
    apply Nat.le_of_mul_le_mul_left _ (bit_pos t)
    have h := fl.1.trans (uv.trans cap)
    rw [bd] at h
    simpa only [s,mul_assoc,mul_comm,mul_left_comm] using h
  let y := x / bit j
  have hy : y ≤ 1 := by
    have q : v ≤ bit j * bit s := by
      rw [bd]
      exact cap.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (bit_pos b)))
    apply (div_le_one pj).mpr
    apply le_of_mul_le_mul_left _ ps
    rw [mul_comm _ (bit j:ℝ)]
    exact hv.trans (by exact_mod_cast q)
  have ab : (w:ℝ) / bit s ≤ y := by
    apply (div_le_div_iff₀ ps pj).mpr
    rw [mul_comm x]
    exact (show (w:ℝ)*bit j ≤ u by exact_mod_cast fl.1).trans hu
  have gap : (bit s:ℝ)*(y-w/bit s) ≤ ↑(v-u+2:ℕ) := by
    rw [mul_sub,mul_div_cancel₀ _ ps.ne',Nat.cast_add,Nat.cast_sub uv,Nat.cast_ofNat]
    unfold y
    rw [← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ pj]
    have h : (u:ℝ) ≤ (w+1:ℝ)*bit j := by exact_mod_cast fl.2
    have g := mul_le_mul_of_nonneg_left p1 (sub_nonneg.mpr (by exact_mod_cast uv : (u:ℝ) ≤ v))
    change (bit s:ℝ)*x ≤ v at hv
    linarith
  have g := wiggle ps (burst_ok k b w small) (by positivity) ab hy gap
  have zz : Real.exp y ^ (2^j:ℕ) = Real.exp x := by
    rw [← Real.exp_nat_mul,← bit_eq j]
    unfold y
    rw [mul_div_cancel₀ _ pj.ne']
  rw [← zz]
  apply iterate
  · exact g.1
  · unfold e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    exact g.2


theorem digits {l h S A B : ℕ} (p : 0 < S) (x : ℝ)
    (u : (l:ℝ) ≤ S*x) (v : (S:ℝ)*x ≤ h)
    (a : (l/S*B+A)*S ≤ l*B) (b : h*B < (l/S*B+(A+1))*S) :
    ∃ m : ℕ, (A:ℝ) ≤ (x-m)*B ∧ (x-m)*B < (A:ℝ)+1 := by
  refine ⟨l/S, ?_, ?_⟩
  · have t : ((↑(l/S):ℝ)*B+A)*S ≤ (l:ℝ)*B := by exact_mod_cast a
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by positivity)
    linarith only [t,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg B)]
  · have t : (h:ℝ)*B < ((↑(l/S):ℝ)*B+(A+1))*S := by exact_mod_cast b
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ S by positivity)
    linarith only [t,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg B)]

def holds (x : ℝ) (u v : ℕ) : Prop := (u:ℝ) ≤ scale*x ∧ (scale:ℝ)*x ≤ v

theorem step {x : ℝ} {u v w l h r : ℕ} (g : holds x u v) (cap : v ≤ r*scale)
    (hr : r ≤ bit 23)
    (hm : w = burst depth base (u >>> squarings))
    (hl : l = iter N 0 squarings w)
    (hh : h = iter N 1 squarings (w+(16^(depth+1)+9*(v-u+2)))) :
    holds (Real.exp x) l h := by
  subst l h w
  exact correct depth base 23 u v x g.1 g.2 (cap.trans (Nat.mul_le_mul_right _ hr))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def mid1 : { v : ℕ // v = burst depth base (scale >>> squarings) } := by
  have E : burst depth base (scale >>> squarings) = burst depth base (scale >>> squarings) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def lo1 : { v : ℕ // v = iter N 0 squarings mid1.val } := by
  have E : iter N 0 squarings mid1.val = iter N 0 squarings mid1.val := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def hi1 : { v : ℕ // v = iter N 1 squarings (mid1.val+(16^(depth+1)+9*(scale-scale+2))) } := by
  have E : iter N 1 squarings (mid1.val+(16^(depth+1)+9*(scale-scale+2))) = iter N 1 squarings (mid1.val+(16^(depth+1)+9*(scale-scale+2))) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def mid2 : { v : ℕ // v = burst depth base (lo1.val >>> squarings) } := by
  have E : burst depth base (lo1.val >>> squarings) = burst depth base (lo1.val >>> squarings) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def lo2 : { v : ℕ // v = iter N 0 squarings mid2.val } := by
  have E : iter N 0 squarings mid2.val = iter N 0 squarings mid2.val := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def hi2 : { v : ℕ // v = iter N 1 squarings (mid2.val+(16^(depth+1)+9*(hi1.val-lo1.val+2))) } := by
  have E : iter N 1 squarings (mid2.val+(16^(depth+1)+9*(hi1.val-lo1.val+2))) = iter N 1 squarings (mid2.val+(16^(depth+1)+9*(hi1.val-lo1.val+2))) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def mid3 : { v : ℕ // v = burst depth base (lo2.val >>> squarings) } := by
  have E : burst depth base (lo2.val >>> squarings) = burst depth base (lo2.val >>> squarings) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def lo3 : { v : ℕ // v = iter N 0 squarings mid3.val } := by
  have E : iter N 0 squarings mid3.val = iter N 0 squarings mid3.val := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def hi3 : { v : ℕ // v = iter N 1 squarings (mid3.val+(16^(depth+1)+9*(hi2.val-lo2.val+2))) } := by
  have E : iter N 1 squarings (mid3.val+(16^(depth+1)+9*(hi2.val-lo2.val+2))) = iter N 1 squarings (mid3.val+(16^(depth+1)+9*(hi2.val-lo2.val+2))) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def mid4 : { v : ℕ // v = burst depth base (lo3.val >>> squarings) } := by
  have E : burst depth base (lo3.val >>> squarings) = burst depth base (lo3.val >>> squarings) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def lo4 : { v : ℕ // v = iter N 0 squarings mid4.val } := by
  have E : iter N 0 squarings mid4.val = iter N 0 squarings mid4.val := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
noncomputable def hi4 : { v : ℕ // v = iter N 1 squarings (mid4.val+(16^(depth+1)+9*(hi3.val-lo3.val+2))) } := by
  have E : iter N 1 squarings (mid4.val+(16^(depth+1)+9*(hi3.val-lo3.val+2))) = iter N 1 squarings (mid4.val+(16^(depth+1)+9*(hi3.val-lo3.val+2))) := rfl
  conv_lhs at E => whnf
  exact ⟨_,E⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem numeric :
    hi1.val ≤ 3 * scale ∧ hi2.val ≤ 16 * scale ∧ hi3.val ≤ 4194304 * scale ∧
    (lo4.val/scale*10^18+221202999792117653)*scale ≤ lo4.val*10^18 ∧
    hi4.val*10^18 < (lo4.val/scale*10^18+(221202999792117653+1))*scale := by
  decide +kernel

open OMA.S_oeis_a225053

theorem start : holds (tower 0) scale scale := by
  rw [tower]
  exact ⟨le_of_eq (mul_one _).symm,le_of_eq (mul_one _)⟩

theorem certificate : holds (tower 4) lo4.val hi4.val := by
  have t1 : holds (tower 1) lo1.val hi1.val :=
    step start (le_of_eq (one_mul _).symm) (by decide)
      mid1.property lo1.property hi1.property
  have t2 : holds (tower 2) lo2.val hi2.val :=
    step t1 numeric.1 (by decide) mid2.property lo2.property hi2.property
  have t3 : holds (tower 3) lo3.val hi3.val :=
    step t2 numeric.2.1 (by decide) mid3.property lo3.property hi3.property
  exact step t3 numeric.2.2.1 (by decide) mid4.property lo4.property hi4.property

end ExpBurst

open ExpBurst OMA.S_oeis_a225053

theorem OMA.solution : OMA.R_oeis_a225053_R1_H3_R1.H1 := by
  have g := digits (bit_pos N) (tower 4) certificate.1 certificate.2
    numeric.2.2.2.1 numeric.2.2.2.2
  unfold OMA.R_oeis_a225053_R1_H3_R1.H1
  norm_num only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one] at g
  convert g using 1
  norm_num

