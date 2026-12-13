import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R3
import Mathlib
/-! An obstruction for five powers of three. Related three-term case:
Yi Yu, aiXiv 2612.02173. All finite subclaims here are checked by the kernel. -/
namespace FivePowers
open Nat


def P : ℕ := 3^29
def b : ℕ := 19874553409459
def F (i : ℕ) := 2^(3^i)
def L (i : ℕ) := 3^(i+1)
def modF (m : ℕ) : ℕ → ℕ
  | 0 => 2%m
  | i+1 => (modF m i)^3%m

theorem modF_ok (m i : ℕ) : modF m i ≡ F i [MOD m] := by
  induction i with
  | zero => simpa [modF,F] using Nat.mod_modEq 2 m
  | succ i ih =>
    rw [modF,show F (i+1)=F i^3 by unfold F; rw [pow_succ 3 i,pow_mul]]
    exact (Nat.mod_modEq _ _).trans (ih.pow 3)

theorem shift (i : ℕ) (hi : 28 ≤ i) : F i + 1 ≡ L i*b [MOD L i*P] := by
  induction i,hi using Nat.le_induction with
  | base =>
    exact ((modF_ok (L 28*P) 28).symm.add_right 1).trans (by decide +kernel)
  | succ i hi ih =>
    have dvd : P ∣ L i := pow_dvd_pow 3 (by omega : 29 ≤ i+1)
    have h : L i ∣ F i + 1 :=
      (ih.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
    have q := mul_dvd_mul h (dvd_trans dvd h)
    have tr : 3*(F i+1)^2 ≡ 0 [MOD 3*(L i*P)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left _ (by rwa [pow_two]))
    have cube : (F i+1)^3 ≡ 0 [MOD 3*(L i*P)] := by
      have u : 3 ∣ F i+1 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero i)) h
      rw [pow_succ',pow_two]
      exact Nat.modEq_zero_iff_dvd.mpr (mul_dvd_mul u q)
    have t := (cube.add (ih.mul_left' 3))
    rw [show (F i+1)^3+3*(F i+1)=F (i+1)+1+3*(F i+1)^2 by
      rw [show F (i+1)=F i^3 by unfold F; rw [pow_succ 3 i,pow_mul]]; ring,zero_add] at t
    rw [show L (i+1)=3*L i by unfold L; rw [pow_succ'],mul_assoc 3,mul_assoc 3]
    exact ((Nat.ModEq.refl (F (i+1)+1)).add tr.symm |>.trans t) |>.of_dvd (dvd_refl _)

def has (x : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => x%3 == 2 || has (x/3) n

theorem has_ok (x n : ℕ) (h : has x n = true) : ∃ a < n, x/3^a%3 = 2 := by
  induction n generalizing x with
  | zero => simp [has] at h
  | succ n ih =>
    rw [has,Bool.or_eq_true] at h
    rcases h with t|t
    · exact ⟨0,by omega,by simpa using t⟩
    obtain ⟨a,u,v⟩ := ih _ t
    exact ⟨a+1,by omega,by rw [pow_succ',← Nat.div_div_eq_div_mul]; exact v⟩


theorem digit_eq {x y m : ℕ} (e : x ≡ y [MOD 3^m]) (a : ℕ) (h : a < m) :
    x/3^a%3 = y/3^a%3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y,← pow_succ]
  exact congrArg (fun z => z/3^a) (show x % 3^(a+1) = y % 3^(a+1) from
    e.of_dvd (pow_dvd_pow _ h))

theorem move {x y m : ℕ} (e : x ≡ y [MOD 3^m]) (h : has y m = true) :
    ∃ a < m, x/3^a%3 = 2 := by
  obtain ⟨i,u,v⟩ := has_ok y m h
  exact ⟨i,u,(digit_eq e i u).trans v⟩

theorem block (d x u v : ℕ) (lt : u < L d)
    (e : x ≡ u+L d*v [MOD L d*P]) (h : has v 29 = true) :
    ∃ a < d+30, x/3^a%3 = 2 := by
  obtain ⟨i,l,p⟩ := has_ok v 29 h
  unfold L P at e
  rw [← pow_add] at e
  refine ⟨d+1+i,by omega,?_⟩
  rw [digit_eq e _ (by omega : d+1+i < d+1+29),pow_add 3 (d+1),← Nat.div_div_eq_div_mul]
  change ((u+L d*v)/L d)/3^i%3=2
  rw [Nat.add_mul_div_left _ _ (by unfold L; positivity),Nat.div_eq_of_lt lt,zero_add]
  exact p

theorem oddL (d : ℕ) : Odd (L d) := (show Odd (3:ℕ) by decide).pow

theorem castF (d a : ℕ) (hd : 28 ≤ d) :
    F (d+a) + 1 ≡ L d * (b*3^(min a 29)) [MOD L d*P] := by
  have eq : L (d+a) = L d * 3^a := by unfold L; rw [← pow_add]; ring_nf
  have u := shift (d+a) (by omega)
  rw [eq] at u
  have e := u.of_dvd (mul_dvd_mul (dvd_mul_right (L d) (3^a)) (dvd_refl P))
  have g : 3^a ≡ 3^(min a 29) [MOD P] := by
    rcases le_total a 29 with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 h)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  refine e.trans ?_
  rw [mul_assoc,mul_comm (3^a)]
  exact (g.mul_left b).mul_left' (L d)

def M : ℕ := 3^69
def negF (a : ℕ) := M - modF M a
def seed (i j : ℕ) := M - (modF M i*modF M j*((M+1)/2))%M
def first (x : ℕ) : ℕ → ℕ
 | 0 => 0
 | w+1 => if x%3=2 then 0 else first (x/3) w + 1

def branch (x w lo : ℕ) (g : ℕ → Bool) : Bool :=
  let z := first x w
  decide (z < w) && (List.range z).all (fun t => decide (t < lo) || g t)
def step (x t : ℕ) := x*negF t%M
def test (i j : ℕ) :=
  let w := j+35
  let x := seed i j
  branch x w (max (i+1) j) fun k =>
    branch (step x k) w k fun l =>
      branch (step (step x k) l) w l fun m =>
        has (step (step (step x k) l) m) w

def high (a c d e : ℕ) :=
  (b*(1+3^a+3^c+3^d+3^e)+P-1)*((P+1)/2)
def side (i a c d : ℕ) :=
  P - (2^(3^i-1)*b*(1+3^a+3^c+3^d))%P

def triangle (g : ℕ → ℕ → ℕ → ℕ → Bool) (start : ℕ) :=
  (List.range 30).all fun c => decide (c < start) ||
    (List.range 30).all fun d => decide (d < c) ||
      (List.range 30).all fun e => decide (e < d) || g start c d e

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem certA : (List.range 30).all (triangle (fun a c d e => has (high a c d e) 29)) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem certB : (List.range 3).all (fun i => (List.range 30).all (fun a =>
    (List.range 30).all (fun c => decide (c < a) ||
      (List.range 30).all (fun d => decide (d < c) || has (side i a c d) 29)))) = true := by
  decide +kernel

def start1 (i : ℕ) := modF M i*((M+1)/2)%M
theorem certC : (List.range 28).all (fun i =>
    decide (i < 3) || has (start1 i) 35) = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem certD : (List.range 28).all (fun i => (List.range 35).all (fun j =>
  decide (j < i) || test i j)) = true := by decide +kernel

theorem reaches (x w : ℕ) (h : first x w < w) : x/3^(first x w)%3=2 := by
  induction w generalizing x with
  | zero => omega
  | succ w ih =>
    rw [first] at h ⊢
    split_ifs at h ⊢ with g
    · simpa using g
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact ih _ (by omega)

theorem link {x y w lo a : ℕ} {g : ℕ → Bool} (hle : lo ≤ a)
    (tail : y ≡ x [MOD 3^(min 69 (a+1))]) (wlim : w ≤ 69) (ok : branch x w lo g = true) :
    (∃ i < w, y/3^i%3=2) ∨ g a = true := by
  simp only [branch,Bool.and_eq_true,decide_eq_true_eq] at ok
  by_cases h : first x w ≤ a
  · exact .inl ⟨_,ok.1,(digit_eq tail _ (by omega : first x w < min 69 (a+1))).trans
      (reaches _ _ ok.1)⟩
  have t := List.all_eq_true.mp ok.2 a (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at t
  exact Or.inr (t.resolve_left hle.not_gt)

theorem minus_one (i : ℕ) : 3^(i+1) ∣ F i+1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have t : 3 ∣ F i+1 := (dvd_pow_self 3 (Nat.succ_ne_zero i)).trans ih
    have e : 3 ∣ F i ^ 2 - F i + 1 := by
      have z : F i % 3 = 2 := by omega
      have sub : F i ≤ F i ^ 2 := Nat.le_self_pow (by decide) _
      have u : F i ^ 2 % 3 = 1 := by rw [pow_two,Nat.mul_mod,z]
      omega
    rw [show F (i+1)=F i^3 by unfold F; rw [pow_succ 3 i,pow_mul],pow_succ 3 (i+1)]
    have sub : F i ≤ F i ^ 2 := Nat.le_self_pow (by decide) _
    rw [show F i ^ 3 + 1 = (F i+1)*(F i ^ 2 - F i + 1) by
      have y := Nat.sub_add_cancel sub
      nlinarith [congrArg (fun z => F i*z) y]]
    exact mul_dvd_mul ih e

theorem neg_ok (a : ℕ) : negF a + F a ≡ 0 [MOD M] := by
  have e : modF M a < M := by
    cases a <;> rw [modF] <;> exact Nat.mod_lt _ (by decide)
  refine ((modF_ok M a).symm.add_left (negF a)).trans ?_
  rw [negF,Nat.sub_add_cancel e.le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

theorem seed_ok (i j : ℕ) : 2*seed i j + F i*F j ≡ 0 [MOD M] := by
  let z := modF M i*modF M j*((M+1)/2)
  have f : seed i j + z ≡ 0 [MOD M] := by
    refine ((Nat.mod_modEq z M).symm.add_left (seed i j)).trans ?_
    change M-z%M+z%M ≡ 0 [MOD M]
    rw [Nat.sub_add_cancel (Nat.mod_lt z (by decide : 0 < M)).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have v : 2*z ≡ F i*F j [MOD M] := by
    unfold z
    rw [mul_left_comm,show 2*((M+1)/2)=M+1 by decide,mul_add,mul_one,mul_comm _ M]
    exact Nat.ModEq.modulus_mul_add.trans ((modF_ok M i).mul (modF_ok M j))
  have g := f.mul_left 2
  rw [mul_add,mul_zero] at g
  exact (v.symm.add_left _).trans g

theorem pair {M x y a b : ℕ} (u : x+y ≡ 0 [MOD M]) (v : a+b ≡ 0 [MOD M]) :
    x*a ≡ y*b [MOD M] := by
  have g := u.mul_right a
  have h := v.mul_left y
  rw [add_mul,zero_mul] at g
  rw [mul_add,mul_zero,add_comm] at h
  exact (g.trans h.symm).add_right_cancel' _

theorem step_ok (x a : ℕ) : step x a ≡ x*negF a [MOD M] := Nat.mod_modEq _ _

theorem stop {x y a e : ℕ} (h : y ≡ step x a [MOD 3^e]) (le : min 69 (a+1) ≤ e) :
    y ≡ x [MOD 3^(min 69 (a+1))] := by
  have dm : 3^(min 69 (a+1)) ∣ M := pow_dvd_pow _ (min_le_left _ _)
  have dv : 3^(min 69 (a+1)) ∣ F a+1 :=
    (pow_dvd_pow _ (min_le_right _ _)).trans (minus_one a)
  have p := ((neg_ok a).of_dvd dm).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm
  rw [add_comm (F a)] at p
  have g := (p.add_right_cancel' _).mul_left x
  rw [mul_one] at g
  exact ((h.of_dvd (pow_dvd_pow _ le)).trans ((step_ok _ _).of_dvd dm)).trans g

def X (i j k l m : ℕ) := 2^(3^i+3^j+3^k+3^l+3^m-1)

theorem twice (i j k l m : ℕ) :
    2*X i j k l m = F i*F j*F k*F l*F m := by
  unfold X F
  rw [← pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity)),
    pow_add,pow_add 2 (3^i+3^j+3^k),pow_add 2 (3^i+3^j),pow_add 2 (3^i)]

theorem fullStep (i j k l m : ℕ) :
    X i j k l m ≡ step (step (step (seed i j) k) l) m [MOD 3^69] := by
  have g := pair (seed_ok i j) (neg_ok k)
  have f := pair (neg_ok l) (neg_ok m)
  have p := g.mul f
  rw [← mul_assoc,← mul_assoc,← twice] at p
  have h := (step_ok (step (step (seed i j) k) l) m).trans
    (((step_ok _ _).trans ((step_ok _ _).mul_right _)).mul_right _)
  have e := (h.mul_left 2)
  rw [← mul_assoc,← mul_assoc,← mul_assoc] at e
  exact (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr
    (show Odd M by decide)) (e.trans p)).symm

theorem smallCase (i j k l m : ℕ) (ik : i < k) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (hj : j < 35) (ok : test i j = true) :
    ∃ a < j+35, X i j k l m/3^a%3 = 2 := by
  have p := fullStep i j k l m
  have t := stop p (min_le_left _ _)
  have u := stop t (by omega)
  have v := stop u (by omega)
  rcases link (max_le ik jk) v (by omega : j+35 ≤ 69) ok with h|h
  · exact h
  rcases link kl u (by omega : j+35 ≤ 69) h with q|q
  · exact q
  rcases link lm t (by omega : j+35 ≤ 69) q with e|e
  · exact e
  exact move (p.of_dvd (pow_dvd_pow 3 (by omega : j+35 ≤ 69))) e

theorem central (i j k l m : ℕ) (hj : 35 ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (test : has (start1 i) 35 = true) :
    ∃ a < j+35, X i j k l m/3^a%3 = 2 := by
  have neg (t : ℕ) (ht : 35 ≤ t) : F t + 1 ≡ 0 [MOD 3^35] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ (show 35 ≤ t+1 by omega)).trans (minus_one t))
  have g := (pair (neg j hj) (neg k (by omega))).mul
    (pair (neg l (by omega)) (neg m (by omega)))
  have a : 2*X i j k l m ≡ F i [MOD 3^35] := by
    rw [twice]
    simpa only [one_mul,mul_one,← mul_assoc] using g.mul_left (F i)
  have f : 2*start1 i ≡ F i [MOD M] := by
    refine ((Nat.mod_modEq _ M).mul_left 2).trans ?_
    rw [mul_left_comm,show 2*((M+1)/2)=M+1 by decide,mul_add,mul_one,mul_comm _ M]
    exact Nat.ModEq.modulus_mul_add.trans (modF_ok M i)
  have g' := a.trans (f.of_dvd (pow_dvd_pow 3 (by decide : 35 ≤ 69))).symm
  obtain ⟨z,lz,e⟩ := move (Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left 35) g') test
  exact ⟨z,by omega,e⟩

theorem quad {R : Type} [CommRing R] (l s x y z : R) (h : l^2=0) :
    (l*s-1)*(l*(s*x)-1)*(l*(s*y)-1)*(l*(s*z)-1) = 1-l*(s*(1+x+y+z)) := by
  linear_combination
    (s^2*(x+y+z+x*y+x*z+y*z)-l*s^3*(x*y+x*z+y*z+x*y*z)+l^2*s^4*x*y*z)*h

theorem quadNat (x y z a l p s u v w : ℕ) (h : p ∣ l)
    (e : x+1 ≡ l*s [MOD l*p]) (f : y+1 ≡ l*(s*u) [MOD l*p])
    (g : z+1 ≡ l*(s*v) [MOD l*p]) (q : a+1 ≡ l*(s*w) [MOD l*p]) :
    x*y*z*a + l*(s*(1+u+v+w)) ≡ 1 [MOD l*p] := by
  rw [← ZMod.natCast_eq_natCast_iff] at e f g q ⊢
  push_cast at e f g q ⊢
  have t : (l:ZMod (l*p))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rw [eq_sub_of_add_eq e,eq_sub_of_add_eq f,eq_sub_of_add_eq g,eq_sub_of_add_eq q,
    quad _ _ _ _ _ t,sub_add_cancel]

theorem fiveNat (x y z a e l p s u v w r : ℕ) (h : p ∣ l)
    (hx : x+1 ≡ l*s [MOD l*p]) (hy : y+1 ≡ l*(s*u) [MOD l*p])
    (hz : z+1 ≡ l*(s*v) [MOD l*p]) (ha : a+1 ≡ l*(s*w) [MOD l*p])
    (he : e+1 ≡ l*(s*r) [MOD l*p]) :
    x*y*z*a*e + 1 ≡ l*(s*(1+u+v+w+r)) [MOD l*p] := by
  rw [← ZMod.natCast_eq_natCast_iff] at hx hy hz ha he ⊢
  push_cast at hx hy hz ha he ⊢
  have t : (l:ZMod (l*p))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rw [eq_sub_of_add_eq hx,eq_sub_of_add_eq hy,eq_sub_of_add_eq hz,eq_sub_of_add_eq ha,
    eq_sub_of_add_eq he,quad _ _ _ _ _ t]
  linear_combination -((s:ZMod (l*p))^2*r*(1+u+v+w))*t

theorem alpha (a c d e : ℕ) :
    2*high a c d e+1 ≡ b*(1+3^a+3^c+3^d+3^e) [MOD P] := by
  let v := b*(1+3^a+3^c+3^d+3^e)
  have eq : v+P-1+1=v+P := Nat.sub_add_cancel (by unfold P; omega)
  have h : 2*((P+1)/2)=P+1 := by decide
  change 2*((v+P-1)*((P+1)/2))+1 ≡ v [MOD P]
  rw [mul_left_comm,h,show (v+P-1)*(P+1)+1 = P*(v+P-1+1)+v by nlinarith]
  exact Nat.ModEq.modulus_mul_add

theorem beta (i a c d : ℕ) : side i a c d + 2^(3^i-1)*b*(1+3^a+3^c+3^d) ≡ 0 [MOD P] := by
  let v := 2^(3^i-1)*b*(1+3^a+3^c+3^d)
  have h := Nat.mod_lt v (by unfold P; decide : 0 < P)
  change P-v%P+v ≡ 0 [MOD P]
  exact ((Nat.mod_modEq v P).symm.add_left (P-v%P)).trans
    (by rw [Nat.sub_add_cancel h.le]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem offset (i j : ℕ) (u : i ≤ j) (hi : 28 ≤ i) :
    F j+1 ≡ L i*(b*3^(min (j-i) 29)) [MOD L i*P] := by
  simpa only [Nat.add_sub_of_le u] using castF i (j-i) hi

theorem highCase (i j k l m : ℕ) (hi : 28 ≤ i) (ij : i ≤ j)
    (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (tab : has (high (min (j-i) 29) (min (k-i) 29) (min (l-i) 29) (min (m-i) 29)) 29 = true) :
    ∃ a < j+35, X i j k l m/3^a%3 = 2 := by
  let a := min (j-i) 29
  let c := min (k-i) 29
  let d := min (l-i) 29
  let e := min (m-i) 29
  have t := fiveNat (F i) (F j) (F k) (F l) (F m) (L i) P b (3^a) (3^c) (3^d) (3^e)
    (pow_dvd_pow _ (by omega : 29 ≤ i+1)) (shift i hi) (offset i j ij hi)
    (offset i k (by omega) hi) (offset i l (by omega) hi) (offset i m (by omega) hi)
  have odd := Nat.odd_iff.mp (oddL i)
  have form : L i*(2*high a c d e+1)=2*(L i/2+L i*high a c d e)+1 := by
    have eq : L i=2*(L i/2)+1 := by omega
    nlinarith
  have p := ((alpha a c d e).mul_left' (L i)).symm
  rw [form] at p
  have h := t.trans p
  rw [← twice] at h
  have cop : Nat.Coprime (L i*P) 2 := Nat.coprime_two_right.mpr
    ((oddL i).mul (by decide : Odd P))
  have small : L i/2 < L i := Nat.div_lt_self (by unfold L; positivity) (by decide)
  obtain ⟨q,hq,y⟩ := block i _ _ _ small
    (Nat.ModEq.cancel_left_of_coprime cop (h.add_right_cancel' 1)) tab
  exact ⟨q,by omega,y⟩

theorem sideCase (i j k l m : ℕ) (hi : i < 3) (hj : 35 ≤ j)
    (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (tab : has (side i (min (k-j) 29) (min (l-j) 29) (min (m-j) 29)) 29 = true) :
    ∃ a < j+35, X i j k l m/3^a%3 = 2 := by
  let a := min (k-j) 29
  let c := min (l-j) 29
  let d := min (m-j) 29
  let w := 2^(3^i-1)
  have t := (quadNat (F j) (F k) (F l) (F m) (L j) P b (3^a) (3^c) (3^d)
    (pow_dvd_pow _ (by omega : 29 ≤ j+1)) (shift j (by omega)) (offset j k jk (by omega))
    (offset j l (by omega) (by omega)) (offset j m (by omega) (by omega))).mul_left w
  rw [mul_one,mul_add,mul_left_comm w (L j),← mul_assoc w b] at t
  have u := ((beta i a c d).mul_left' (L j)).add_left w
  rw [mul_zero,add_zero,mul_add,← add_assoc] at u
  have h := Nat.ModEq.add_right_cancel' _ (t.trans u.symm)
  have sm : w < L j := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 6 ≤ j+1))
    unfold w
    interval_cases i <;> decide
  obtain ⟨q,hq,e⟩ := block j _ _ _ sm h tab
  have eq : X i j k l m=w*(F j*F k*F l*F m) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have ww : 2*w=F i := by
      unfold w F
      rw [← pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))]
    rw [twice,← mul_assoc,ww]
    ring
  exact ⟨q,by omega,by rw [eq]; exact e⟩

theorem fetchA (a c d e : ℕ) (u : a ≤ c) (v : c ≤ d) (s : d ≤ e) (l : e < 30) :
    has (high a c d e) 29 = true := by
  have t := List.all_eq_true.mp certA a (List.mem_range.mpr (by omega))
  unfold triangle at t
  have t₁ := List.all_eq_true.mp t c (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq] at t₁
  have t₂ := List.all_eq_true.mp (t₁.resolve_left u.not_gt) d (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq] at t₂
  have t₃ := List.all_eq_true.mp (t₂.resolve_left v.not_gt) e (List.mem_range.mpr l)
  rw [Bool.or_eq_true, decide_eq_true_eq] at t₃
  exact t₃.resolve_left s.not_gt

theorem fetchB (i a c d : ℕ) (hi : i < 3) (u : a ≤ c) (v : c ≤ d) (l : d < 30) :
    has (side i a c d) 29 = true := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp certB i
    (List.mem_range.mpr hi)) a (List.mem_range.mpr (by omega))
  have t₁ := List.all_eq_true.mp t c (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq] at t₁
  have t₂ := List.all_eq_true.mp (t₁.resolve_left u.not_gt) d (List.mem_range.mpr l)
  rw [Bool.or_eq_true, decide_eq_true_eq] at t₂
  exact t₂.resolve_left v.not_gt

theorem five (i j k l m : ℕ) (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (ik : i < k) : ∃ a < j+35, X i j k l m/3^a%3 = 2 := by
  by_cases hi : 28 ≤ i
  · exact highCase i j k l m hi ij jk kl lm
      (fetchA _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  by_cases hj : 35 ≤ j
  · by_cases sm : i < 3
    · exact sideCase i j k l m sm hj jk kl lm (fetchB _ _ _ _ sm (by omega) (by omega) (by omega))
    have tc := List.all_eq_true.mp certC i (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true,decide_eq_true_eq] at tc
    exact central i j k l m hj jk kl lm (tc.resolve_left sm)
  have f := List.all_eq_true.mp (List.all_eq_true.mp certD i (List.mem_range.mpr (by omega)))
    j (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at f
  exact smallCase i j k l m ik jk kl lm (by omega) (f.resolve_left ij.not_gt)

theorem powerEq (d a e : ℕ) (eq : a ≡ e [MOD 2*3^d]) :
    2^a ≡ 2^e [MOD 3^(d+1)] := by
  have h := Nat.modEq_zero_iff_dvd.mpr (minus_one d)
  have per : 2^(2*3^d) ≡ 1 [MOD 3^(d+1)] := by
    rw [mul_comm,pow_mul,pow_two]
    simpa [F] using pair h h
  have red (x : ℕ) : 2^x ≡ 2^(x%(2*3^d)) [MOD 3^(d+1)] := by
    conv_lhs => rw [← Nat.mod_add_div x (2*3^d),pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (per.pow (x/(2*3^d))).mul_left (2^(x%(2*3^d)))
  exact (red a).trans (by rw [show a%(2*3^d)=e%(2*3^d) from eq]; exact (red e).symm)

theorem classes (i j k l m : ℕ) (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
    (ik : i < k) (n : ℕ) (eq : n ≡ 3^i+3^j+3^k+3^l+3^m-1 [MOD 2*3^(j+34)]) :
    ∃ a ≤ j+34, 2^n/3^a%3=2 := by
  obtain ⟨a,ha,h⟩ := five i j k l m ij jk kl lm ik
  exact ⟨a,by omega,(digit_eq (powerEq (j+34) _ _ eq) a ha).trans h⟩


theorem miss (x n : ℕ) (h : has x n = false) :
    ∀ a < n, x/3^a%3 ≠ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [has,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
    rintro (_|a) ha
    · simpa using h.1
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact ih _ h.2 a (by omega)



def attains (i j k l m : ℕ) : Prop :=
  X i j k l m/3^(j+34)%3=2 ∧ ∀ a < j+34, X i j k l m/3^a%3 ≠ 2

theorem atIndex (i j k l m : ℕ) (hj : j+34 < 69)
    (f : has (step (step (step (seed i j) k) l) m) (j+34) = false)
    (s : step (step (step (seed i j) k) l) m / 3^(j+34) % 3 = 2) :
    attains i j k l m := by
  have u := fullStep i j k l m
  refine ⟨(digit_eq u (j+34) hj).trans s,?_⟩
  intro a ha
  exact fun t => miss _ _ f a ha ((digit_eq u a (lt_trans ha hj)).symm.trans t)

theorem sharp : attains 22 25 31 43 43 :=
  atIndex 22 25 31 43 43 (by decide) (by decide +kernel) (by decide +kernel)

end FivePowers

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H2_R3.H2 := by
  exact FivePowers.classes
