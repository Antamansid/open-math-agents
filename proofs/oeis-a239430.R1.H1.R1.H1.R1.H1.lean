import OMAReductions.R_oeis_a239430_R1_H1_R1_H1_R1
import Mathlib
namespace GoldBits
open Finset

def bits (d k : ℕ) := (2^(d*k)-1)/(2^d-1)

theorem step (d k : ℕ) (pos : 0<d) :
    bits d (k+1) = 1+2^d * bits d k := by
  have two : 2 ≤ 2^d := Nat.one_lt_pow pos.ne' (by decide)
  unfold bits
  rw [pow_mul,pow_mul,← Nat.geomSum_eq two,← Nat.geomSum_eq two,sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum,add_comm]

theorem bit (d k j : ℕ) (pos : 0<d) (lo : j<k) :
    (bits d k).testBit (j*d) = true := by
  induction j generalizing k with
  | zero =>
    obtain _|k := k
    · omega
    rw [step _ _ pos,zero_mul,Nat.testBit_zero]
    have z := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 pos.ne')
    rw [Nat.add_mod,Nat.mul_mod,z,zero_mul]
    decide
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [step _ _ pos, Nat.succ_mul,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by exact Nat.one_lt_pow pos.ne' (by decide)), zero_add]
    exact ih k (by omega)

def strike (N d : ℕ) := (bits d (N/d+1)) <<< (d*d)

def composites (N b : ℕ) :=
  (List.range b).foldr (fun i a => strike N (2*i+3) ||| a) (strike N 2 ||| 3)

def primes (N b : ℕ) := (2^(N+1)-1) ^^^ composites N b

theorem include_bit {F : ℕ → ℕ} {l : List ℕ} {n a : ℕ}
    (h : a.testBit n = true ∨ ∃ i ∈ l, (F i).testBit n = true) :
    (l.foldr (fun i v => F i ||| v) a).testBit n = true := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases h with t|⟨j,hj,t⟩
    · exact .inr (ih (.inl t))
    rcases List.mem_cons.mp hj with rfl|u
    · exact .inl t
    · exact .inr (ih (.inr ⟨j,u,t⟩))

theorem strike_ok {n N d : ℕ} (size : n ≤ N) (p : 0<d) (dv : d∣n) (lo : d ≤ n/d) :
    (strike N d).testBit n = true := by
  have eq := Nat.div_mul_cancel dv
  have high := Nat.mul_le_mul_right d lo
  have bound : n/d ≤ N/d := Nat.div_le_div_right size
  have sub : (n/d-d)*d=n-d*d := by rw [Nat.sub_mul,eq]
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← sub]
  exact ⟨by omega,bit _ _ _ p (by omega)⟩

theorem composite {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (np : ¬ n.Prime) : (composites N b).testBit n = true := by
  unfold composites
  apply include_bit
  by_cases lo : n<2
  · left
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    interval_cases n <;> decide
  have mp := Nat.minFac_prime (by omega : n≠1)
  have le := Nat.minFac_le_div (by omega : 0<n) np
  have used := strike_ok size mp.pos (Nat.minFac_dvd n) le
  rcases mp.eq_two_or_odd with even|odd
  · left
    rw [even] at used
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inl used
  · right
    have low := mp.two_le
    have small := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
      (((Nat.minFac_sq_le_self (by omega : 0<n) np).trans size).trans_lt cap)
    refine ⟨n.minFac/2-1,List.mem_range.mpr (by omega),?_⟩
    rwa [show 2*(n.minFac/2-1)+3=n.minFac by omega]

theorem prime {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (h : (primes N b).testBit n=true) : n.Prime := by
  by_contra np
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    composite size cap np,decide_eq_true (by omega : n<N+1)] at h
  contradiction


theorem only {d k j : ℕ} (p : 0<d) (h : (bits d k).testBit j=true) : d ∣ j := by
  induction k generalizing j with
  | zero => simp [bits] at h
  | succ k ih =>
    rw [step _ _ p] at h
    by_cases hj : j < d
    · by_cases z : j=0
      · simp [z]
      have h' := Nat.testBit_mod_two_pow (1+2^d*bits d k) d j
      rw [h,decide_eq_true hj,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by exact Nat.one_lt_pow p.ne' (by decide))] at h'
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_pow z (by decide))] at h'
      contradiction
    rw [← Nat.sub_add_cancel (le_of_not_gt hj), Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.one_lt_pow p.ne' (by decide)), zero_add] at h
    rw [← Nat.sub_add_cancel (le_of_not_gt hj)]
    exact dvd_add (ih h) (dvd_refl _)

theorem clean {n d N : ℕ} (p : n.Prime) (dd : 2 ≤ d) :
    (strike N d).testBit n = false := by
  by_contra! e
  have t := Bool.eq_true_of_not_eq_false e
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at t
  have dv := only (by omega : 0<d) t.2
  have dn : d∣n := by
    rw [← Nat.sub_add_cancel t.1]
    exact dvd_add dv (dvd_mul_right _ _)
  have := (Nat.dvd_prime p).mp dn
  have := t.1
  rcases (Nat.dvd_prime p).mp dn with a|a <;> nlinarith

theorem prime_bit {n N b : ℕ} (size : n ≤ N) (p : n.Prime) :
    (primes N b).testBit n=true := by
  have o (l : List ℕ) :
      (l.foldr (fun i a => strike N (2*i+3) ||| a) (strike N 2 ||| 3)).testBit n = false := by
    induction l with
    | nil =>
      have lt : 3<2^n := lt_of_lt_of_le (by decide : 3<2^2)
        (Nat.pow_le_pow_right (by decide) p.two_le)
      simp [clean p (by decide : 2≤2),Nat.testBit_lt_two_pow lt]
    | cons i l ih =>
      rw [List.foldr_cons,Nat.testBit_or,clean p (by omega),ih]
      rfl
  rw [primes,Nat.testBit_xor,composites,o,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : n<N+1)]
  rfl

end GoldBits
namespace TwoWays
open Finset GoldBits

def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

def tiles (d : ℕ) := (List.range d).foldr (fun i a => (2^(i*i)) ||| a) 0

def win (x w : ℕ) := x % 2^w

def flags (R T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0,p,q,a,b =>
    let u := a + (p.testBit 0).toNat
    let v := b + (q.testBit 0).toNat + (q.testBit 1).toNat
    (u,v,(R.testBit (v-u)).toNat,(T.testBit (v-u)).toNat)
  | h+1,p,q,a,b =>
    let s := 2^h
    let l := flags R T h (win p s) (win q (2*s)) a b
    let r := flags R T h (p >>> s) (q >>> (2*s)) l.1 l.2.1
    (r.1,r.2.1,win l.2.2.1 s ||| (r.2.2.1 <<< s),win l.2.2.2 s ||| (r.2.2.2 <<< s))

def shifts (P Q : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | _,[] => (0,0)
  | t,m::ms =>
    let r := shifts P Q (m+1) ms
    if t ≤ m ∧ Q.testBit (m-1)=true then
      let row := P <<< (m+1)
      (row ||| r.1, (row &&& r.1) ||| r.2)
    else (0,0)

def verify (h d b : ℕ) (xs : List ℕ) : Bool :=
  let L := 2^h
  let R := primes (2*L) b
  let r := flags (win R (L/8+100)) (tiles d) h (win (R >>> 1) L) (win (R >>> 1) (2*L)) 0 0
  let cover := (shifts r.2.2.1 r.2.2.2 1 xs).2 ||| (2^21-1)
  (cover % 2^(L+1)) == 2^(L+1)-1

def agrees (p a l : ℕ) := ∀ i < l, p.testBit i=true ↔ (a+1+i).Prime

theorem left {p a l j : ℕ} (h : agrees p a l) (le : j ≤ l) : agrees (win p j) a j := by
  intro i hi
  rw [win,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact h i (by omega)

theorem right {p a l j k : ℕ} (h : agrees p a l) (le : j+k ≤ l) :
    agrees (p >>> j) (a+j) k := by
  intro i hi
  rw [Nat.testBit_shiftRight,h _ (by omega),show a+1+(j+i)=a+j+1+i by omega]

theorem tick {m : ℕ} {u : Bool} (h : u=true ↔ (m+1).Prime) :
    Nat.primeCounting m + u.toNat = Nat.primeCounting (m+1) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ Nat.Prime (m+1)]
  simp only [← h]
  cases u <;> simp

theorem join {x y i l : ℕ} :
    (win x l ||| (y <<< l)).testBit i = true ↔
      (i < l ∧ x.testBit i=true) ∨ (l ≤ i ∧ y.testBit (i-l)=true) := by
  rw [Nat.testBit_or,win,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp


variable {R T : ℕ}

theorem spec (pr : ∀ x, R.testBit x=true → x.Prime)
    (sq : ∀ x, T.testBit x=true → IsSquare x)
    (h n p q : ℕ) (hp : agrees p n (2^h)) (hq : agrees q (2*n) (2*2^h)) :
    let r := flags R T h p q (Nat.primeCounting n) (Nat.primeCounting (2*n))
    r.1=Nat.primeCounting (n+2^h) ∧ r.2.1=Nat.primeCounting (2*(n+2^h)) ∧
    ∀ i < 2^h,
      (r.2.2.1.testBit i=true → (intervalCount (n+1+i)).Prime) ∧
      (r.2.2.2.testBit i=true → IsSquare (intervalCount (n+1+i))) := by
  induction h generalizing n p q with
  | zero =>
    have u := tick (m:=n) (by simpa using hp 0 (by decide) : p.testBit 0=true ↔ (n+1).Prime)
    have v := tick (m:=2*n) (by simpa using hq 0 (by decide) : q.testBit 0=true ↔ (2*n+1).Prime)
    have w := tick (m:=2*n+1) (hq 1 (by decide))
    simp only [flags,u,v,w,pow_zero,show 2*n+1+1=2*(n+1) by omega,true_and]
    intro i hi
    have e (b : Bool) : b.toNat.testBit 0=true ↔ b=true := by cases b <;> decide
    rw [show i=0 by omega,add_zero,e,e]
    exact ⟨pr _,sq _⟩
  | succ h ih =>
    let s := 2^h
    have a := ih n (win p s) (win q (2*s)) (left hp (by unfold s;rw [pow_succ];omega))
      (left hq (by unfold s;rw [pow_succ];omega))
    have b := ih (n+s) (p >>> s) (q >>> (2*s))
      (right hp (by unfold s;rw [pow_succ];omega))
      (by rw [Nat.mul_add]; exact right hq (by unfold s;rw [pow_succ];omega))
    dsimp only [flags]
    rw [a.1,a.2.1]
    have l : n+2^(h+1)=n+s+s := by unfold s;rw [pow_succ];omega
    refine ⟨by rw [l];exact b.1,by rw [l];exact b.2.1,?_⟩
    intro i hi
    rw [pow_succ] at hi
    by_cases small : i < 2^h
    · simp only [join,small,not_le.mpr small,true_and,false_and,or_false]
      exact a.2.2 i small
    · have lo : 2^h ≤ i := le_of_not_gt small
      have u := b.2.2 (i-s) (by unfold s at *;omega)
      rw [show n+s+1+(i-s)=n+1+i by omega] at u
      simp only [join,small,lo,false_and,true_and,false_or]
      exact u

theorem tiles_ok {d k : ℕ} (h : (tiles d).testBit k=true) : IsSquare k := by
  unfold tiles at h
  generalize List.range d = l at h
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim (fun e => ⟨i,e.symm⟩) ih

def hit (P Q n m : ℕ) :=
  0 < m ∧ m < n ∧ Q.testBit (m-1)=true ∧ P.testBit (n-m-1)=true

theorem hits (P Q n t : ℕ) (p : 0 < t) (l : List ℕ) :
    let r := shifts P Q t l
    (r.1.testBit n=true → ∃ m ≥ t, hit P Q n m) ∧
    (r.2.testBit n=true → ∃ u v, u<v ∧ hit P Q n u ∧ hit P Q n v) := by
  induction l generalizing t with
  | nil => simp [shifts]
  | cons m l ih =>
    obtain ⟨one,two⟩ := ih (m+1) (by omega)
    rw [shifts]
    dsimp only
    split
    · rename_i h
      have row (x : (P <<< (m+1)).testBit n=true) : hit P Q n m := by
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at x
        exact ⟨by omega,by omega,h.2,by rw [show n-m-1=n-(m+1) by omega];exact x.2⟩
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      constructor
      · rintro (a|a)
        · exact ⟨m,h.1,row a⟩
        obtain ⟨i,hi,e⟩ := one a
        exact ⟨i,by omega,e⟩
      · rintro (⟨a,b⟩|c)
        · obtain ⟨i,hi,e⟩ := one b
          exact ⟨m,i,by omega,row a,e⟩
        exact two c
    · simp

def good (n k : ℕ) :=
  0 < k ∧ k < n ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))

theorem two {h d b : ℕ} (cap : 2*2^h < (2*b+3)^2)
    (large : 100 ≤ 2^h) (xs : List ℕ) (ok : verify h d b xs=true)
    (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 2^h) :
    ∃ k l, k < l ∧ good n k ∧ good n l := by
  let L := 2^h
  let M := primes (2*L) b
  let r := flags (win M (L/8+100)) (tiles d) h (win (M >>> 1) L)
      (win (M >>> 1) (2*L)) 0 0
  have yes (x : ℕ) (e : (win M (L/8+100)).testBit x=true) : x.Prime := by
    rw [win,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at e
    unfold L at *
    exact prime (by omega) cap e.2
  have set (u : ℕ) (v : u ≤ 2*L) : agrees (win (M >>> 1) u) 0 u := by
    intro i a
    have e : 1+i ≤ 2*L := by omega
    rw [win,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,
      Nat.testBit_shiftRight,zero_add]
    exact ⟨prime e cap,prime_bit e⟩
  have read := (spec yes (fun x => tiles_ok (d:=d) (k:=x)) h 0
    (win (M >>> 1) L) (win (M >>> 1) (2*L)) (set L (by omega)) (set _ le_rfl)).2.2
  have zero : Nat.primeCounting 0=0 := by decide
  rw [Nat.mul_zero,zero] at read
  have from_hit (m : ℕ) (hm : hit r.2.2.1 r.2.2.2 n m) : good n (n-m) := by
    obtain ⟨p,q,s,t⟩ := hm
    have a := (read (m-1) (by omega)).2 s
    have b := (read (n-m-1) (by omega)).1 t
    rw [show 0+1+(m-1)=m by omega] at a
    rw [show 0+1+(n-m-1)=n-m by omega] at b
    exact ⟨by omega,by omega,b,by rwa [show n-(n-m)=m by omega]⟩
  have eq : (((shifts r.2.2.1 r.2.2.2 1 xs).2 ||| (2^21-1)) % 2^(L+1)) =
      2^(L+1)-1 := eq_of_beq ok
  have e := congrArg (fun x : ℕ => x.testBit n) eq
  have lt : n < L+1 := Nat.lt_succ_of_le hi
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true lt,decide_eq_false lo.not_gt,Bool.true_and,Bool.or_false] at e
  obtain ⟨a,b,ab,ha,hb⟩ := (hits _ _ n 1 (by decide) xs).2 e
  have := hb.2.1
  exact ⟨n-b,n-a,by omega,from_hit b hb,from_hit a ha⟩

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 30000 in
def menu : List ℕ := [1,2,3,5,10,12,15,17,18,19,20,36,37,38,39,41,43,44,47,48,82,84,85,86,89,135,137,138,139,140,216,304,305,306,307,308,313,314,315,317,318,319,320,414,419,421,422,423,424,425,426,535,536,537,538,539,540,544,545,717,718,720,721,722,723,871,872,873,883,884,885,886,889,890,891,1072,1073,1074,1075,1076,1093,1094,1095,1096,1102,1104,1105,1106,1109,1110,1117,1118,1276,1332,1333,1334,1335,1521,1522,1525,1526,1527,1528,1529,1530,1531,1532,1533,1797,1798,1799,1800,1804,1805,1806,2050,2051,2052,2056,2057,2058,2059,2060,2061,2062,2064,2367,2368,2369,2370,2376,2380,2397,2398,2400,2725,2726,2727,2728,2739,2741,2749,2750,3066,3067,3068,3069,3070,3071,3417,3418,3419,3420,3837,3838,3839,3840,4314,4702,4707,4708,4709,5137,5138,5139,5140,5141,5142,5143,5144,5147,5148,5149,5150,5677,5678,5679,5680,5681,5682,5685,5686,5687,5688,5692,5697,5698,5699,5701,5702,5703,5704,5705,5711,5717,5718,6219,6220,6226,6227,6228,6229,6230,6231,6232,6233,6234,6235,6236,6732,6735,6736,6739,6740,6741,6742,6743,7329,7330,7342,7343,7344,7345,7346,7347,7348,7350,7357,7358,7866,7867,7868,7879,7880,7883,8494,8495,8496,8501,8502,9126,9127,9128,9133,9134,9137,9138,9139,9141,9142,9946,9947,9957,9959,10582,10583,10589,11241,11243,11244,11251,11252,11253,11254,11255,11258,11259,11260,11266,11267,11917,11918,11919,11920,11921,11922,11937,11938,11940,11945,11946,12817,12826,12828,12829,12830,12831,12832,12833,15357,15358,15405,15406,15413,15414,16252,16254,16255,18009]

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 30000 in
theorem checked : verify 18 182 363 menu=true := by decide +kernel

theorem finite (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 262144) :
    ∃ k l, k < l ∧ good n k ∧ good n l :=
  two (h:=18) (b:=363) (by decide) (by decide) menu checked n lo hi

end TwoWays

theorem OMA.solution : OMA.R_oeis_a239430_R1_H1_R1_H1_R1.H1 := by
  exact TwoWays.finite

