import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1
import Mathlib

/-! A factor table for odd prime powers r^e up to 10^12, e odd at least 3.
Since p>d, p exceeds the square root of r^e-1. The certificate gives
three factors of r^e-1, two too small for p. Either the third is small
too or it is prime and must equal p. A divisor of p+d or a prime
replacement s completes the row. All tests are by kernel reduction. -/
namespace PowerKernel

def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0,i => n%(2*i+1) != 0
  | k+1,i => scan n k i && scan n k (i+2^k)

def checkPrime (n k : ℕ) : Bool :=
  n==2 || (decide (2<n) && n%2==1 && decide (n < (2*2^k+1)^2) && scan n k 1)

theorem scanned {n k i : ℕ} (h : scan n k i = true) (j : ℕ)
    (lo : i ≤ j) (hi : j < i+2^k) : n%(2*j+1) ≠ 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have e : j=i := by omega
    simpa [scan,e] using h
  | succ k ih =>
    rw [scan,Bool.and_eq_true_iff] at h
    rw [pow_succ] at hi
    by_cases c : j < i+2^k
    · exact ih h.1 lo c
    · exact ih h.2 (by omega) (by omega)

theorem prime_ok {n k : ℕ} (h : checkPrime n k = true) : n.Prime := by
  simp only [checkPrime,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with rfl|⟨⟨⟨hn,odd⟩,bound⟩,test⟩
  · decide
  by_contra bad
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  have lt := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (sq.trans_lt bound)
  have pd := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd := Nat.minFac_dvd n
  rcases pd.eq_two_or_odd with eq|od
  · rw [eq,Nat.dvd_iff_mod_eq_zero] at dvd
    omega
  have two := pd.two_le
  have m := scanned test (n.minFac/2) (by omega) (by omega)
  rw [show 2*(n.minFac/2)+1=n.minFac by omega] at m
  exact m (Nat.mod_eq_zero_of_dvd dvd)

def goal (t : ℕ) := ∃ s : ℕ, s.Prime ∧ Odd s ∧ s ≤ 67 ∧ s < t ∧ (s*(t-s)+1).Prime

def hit (t s k : ℕ) : Bool :=
  if k=0 then decide (1<s ∧ s<t ∧ t%s=0)
  else decide (s.Prime ∧ s%2=1 ∧ s ≤ 67 ∧ s<t) && checkPrime (s*(t-s)+1) k

theorem hit_ok {t s k : ℕ} (ht : t.Prime) (h : hit t s k = true) : goal t := by
  unfold hit at h
  split_ifs at h
  · obtain ⟨l,u,d⟩ := of_decide_eq_true h
    have := ht.eq_one_or_self_of_dvd s (Nat.dvd_of_mod_eq_zero d)
    omega
  · rw [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact ⟨s,h.1.1,Nat.odd_iff.mpr h.1.2.1,h.1.2.2.1,h.1.2.2.2,prime_ok h.2⟩

abbrev Data := Sum ℕ (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

def verify (r e : ℕ) : Data → Bool
  |  .inl a => decide (1<a ∧ a<r ∧ r%a=0)
  | .inr (x,y,z,l,s,k) =>
    let n := r^e-1
    decide (x*y*z=n ∧ 0<x ∧ 0<y ∧ 0<z ∧ x*x ≤ n ∧ y*y ≤ n) &&
      (decide (z*z ≤ n) || (checkPrime z l && hit (z+x*y) s k))

def adequate (r e : ℕ) := ∀ p d : ℕ, r.Prime → p.Prime → d<p → p*d+1=r^e →
  (p+d).Prime → goal (p+d)

theorem verify_ok {r e : ℕ} {u : Data} (h : verify r e u = true) : adequate r e := by
  intro p d hr hp lt eq ht
  rcases u with a|⟨x,y,z,l,s,k⟩
  · simp only [verify,decide_eq_true_eq] at h
    have := hr.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h.2.2)
    omega
  simp only [verify,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨prod,xp,yp,zp,xs,ys⟩,last⟩ := h
  have n : r^e-1 = p*d := by omega
  rw [n] at prod xs ys
  have no (a : ℕ) (ap : 0 < a) (asq : a*a ≤ p*d) (dv : p ∣ a) : False := by
    have le := Nat.le_of_dvd ap dv
    have := Nat.mul_le_mul le le
    have := Nat.mul_lt_mul_of_pos_left lt hp.pos
    omega
  have dv : p ∣ x*y*z := prod.symm ▸ dvd_mul_right p d
  rcases hp.dvd_mul.mp dv with left|right
  · rcases hp.dvd_mul.mp left with a|b
    · exact (no x xp xs a).elim
    · exact (no y yp ys b).elim
  rcases last with zs|⟨pz,w⟩
  · rw [n] at zs
    exact (no z zp zs right).elim
  have same := ((prime_ok pz).eq_one_or_self_of_dvd p right).resolve_left hp.ne_one
  subst z
  rw [mul_comm _ p] at prod
  rw [Nat.eq_of_mul_eq_mul_left hp.pos prod] at w
  exact hit_ok ht w

def run (e : ℕ) : ℕ → List Data → Bool
  | _, [] => true
  | j, u::us => verify (2*j+3) e u && run e (j+1) us

def span (e a b : ℕ) := ∀ j, a ≤ j → j < b → adequate (2*j+3) e

theorem part {e a b : ℕ} (us : List Data) (n : b = a + us.length)
    (test : run e a us = true) : span e a b := by
  intro j lo hi
  induction us generalizing a with
  | nil => simp at n; omega
  | cons u us ih =>
    rw [run,Bool.and_eq_true_iff] at test
    rw [List.length_cons] at n
    by_cases h : j=a
    · rw [h]; exact verify_ok test.1
    · exact ih (a:=a+1) (by omega) test.2 (by omega)

theorem join {e a b c : ℕ} (l : span e a b) (r : span e b c) : span e a c := by
  intro j lo hi
  by_cases h : j < b
  · exact l j lo h
  · exact r j (by omega) hi


set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_0_78 : span 3 0 78 := by
  apply part [
    .inr (1,2,13,1,3,0),.inr (2,2,31,2,5,0),.inr (3,6,19,1,3,3),.inl 3,.inr (7,10,19,0,0,0),.inr (4,9,61,2,3,3),
    .inl 3,.inr (4,4,307,4,17,0),.inr (6,9,127,3,5,4),.inl 3,.inr (11,14,79,0,0,0),.inl 5,
    .inl 3,.inr (13,28,67,0,0,0),.inr (6,15,331,4,5,5),.inl 3,.inl 5,.inr (12,63,67,0,0,0),
    .inl 3,.inr (5,8,1723,5,41,0),.inr (7,18,631,4,5,5),.inl 3,.inr (37,46,61,0,0,0),.inl 7,
    .inl 3,.inr (13,28,409,4,3,5),.inl 5,.inl 3,.inr (2,29,3541,5,59,0),.inr (20,97,117,0,0,0),
    .inl 3,.inl 5,.inr (31,49,198,0,0,0),.inl 3,.inr (7,10,5113,6,71,0),.inr (9,24,1801,5,3,6),
    .inl 3,.inl 7,.inr (43,49,234,0,0,0),.inl 3,.inr (38,41,367,0,0,0),.inl 5,
    .inl 3,.inr (8,11,8011,6,7,0),.inl 7,.inl 3,.inl 5,.inr (12,24,3169,5,7,7),
    .inl 3,.inr (5,20,10303,6,101,0),.inr (17,18,3571,5,7,7),.inl 3,.inr (53,127,182,0,0,0),.inr (28,81,571,0,0,0),
    .inl 3,.inr (16,91,991,0,0,0),.inl 5,.inl 3,.inl 7,.inl 11,
    .inl 3,.inl 5,.inr (9,42,5419,6,11,0),.inl 3,.inr (10,13,17293,7,7,0),.inl 7,
    .inl 3,.inr (56,73,629,0,0,0),.inr (23,234,499,0,0,0),.inl 3,.inl 11,.inl 5,
    .inl 3,.inr (37,103,868,0,0,0),.inr (30,105,1093,0,0,0),.inl 3,.inl 5,.inr (13,36,8269,6,3,7)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_78_156 : span 3 78 156 := by
  apply part [
    .inl 3,.inl 7,.inr (67,81,798,0,0,0),.inl 3,.inr (2,83,28057,7,13,0),.inl 13,
    .inl 3,.inr (4,43,30103,7,5,0),.inl 5,.inl 3,.inr (14,89,4603,6,3,7),.inr (79,139,540,0,0,0),
    .inl 3,.inl 5,.inl 11,.inl 3,.inr (70,169,589,0,0,0),.inr (28,144,1783,0,0,0),
    .inl 3,.inr (28,133,2053,0,0,0),.inr (11,54,13267,6,83,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inl 11,.inr (42,195,1147,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inl 13,.inr (18,37,16651,7,5,8),.inl 3,.inr (113,146,709,0,0,0),.inr (97,181,684,0,0,0),
    .inl 3,.inr (29,56,7789,6,5,7),.inl 5,.inl 3,.inr (19,238,3019,0,0,0),.inr (16,45,19441,7,7,8),
    .inl 3,.inl 5,.inl 13,.inl 3,.inr (43,250,1471,0,0,0),.inl 11,
    .inl 3,.inr (61,256,1087,0,0,0),.inl 7,.inl 3,.inr (109,131,1274,0,0,0),.inl 5,
    .inl 3,.inr (67,151,1924,0,0,0),.inr (15,54,24571,7,17,0),.inl 3,.inl 5,.inr (171,193,644,0,0,0),
    .inl 3,.inr (109,280,727,0,0,0),.inr (73,367,846,0,0,0),.inl 3,.inl 7,.inl 17,
    .inl 3,.inr (4,73,86143,8,5,0),.inl 5,.inl 3,.inl 13,.inl 7,
    .inl 3,.inl 5,.inr (54,731,733,0,0,0),.inl 3,.inr (31,190,5107,0,0,0),.inr (181,181,936,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_156_234 : span 3 156 234 := by
  apply part [
    .inl 3,.inr (28,79,14401,6,37,0),.inl 11,.inl 3,.inl 17,.inl 5,
    .inl 3,.inl 7,.inr (42,165,5233,0,0,0),.inl 3,.inl 5,.inr (63,688,883,0,0,0),
    .inl 3,.inl 11,.inl 7,.inl 3,.inr (173,182,1327,0,0,0),.inr (36,551,2143,0,0,0),
    .inl 3,.inr (32,209,6577,0,0,0),.inl 5,.inl 3,.inr (179,499,518,0,0,0),.inl 19,
    .inl 3,.inl 5,.inr (61,234,3463,0,0,0),.inl 3,.inl 7,.inr (73,364,1953,0,0,0),
    .inl 3,.inl 13,.inr (63,787,1098,0,0,0),.inl 3,.inr (2,191,147073,8,5,0),.inl 5,
    .inl 3,.inr (28,97,21673,7,29,0),.inl 17,.inl 3,.inl 5,.inr (99,372,1699,0,0,0),
    .inl 3,.inr (25,112,23029,7,23,0),.inl 13,.inl 3,.inl 11,.inr (17,72,55897,7,239,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (22,247,13537,6,61,0),.inr (20,63,59221,7,31,0),
    .inl 3,.inl 5,.inl 7,.inl 3,.inr (70,397,2881,0,0,0),.inr (81,592,1693,0,0,0),
    .inl 3,.inl 19,.inr (73,558,2077,0,0,0),.inl 3,.inr (17,182,28099,7,13,9),.inl 5,
    .inl 3,.inr (97,448,2083,0,0,0),.inl 11,.inl 3,.inl 5,.inr (42,228,9967,6,7,8),
    .inl 3,.inr (373,460,571,0,0,0),.inr (77,342,3769,0,0,0),.inl 3,.inr (38,233,11503,6,31,9),.inl 7]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_234_312 : span 3 234 312 := by
  apply part [
    .inl 3,.inl 11,.inl 5,.inl 3,.inr (86,239,5347,0,0,0),.inl 13,
    .inl 3,.inl 5,.inr (63,162,11317,6,29,9),.inl 3,.inr (49,370,6529,0,0,0),.inl 17,
    .inl 3,.inl 7,.inr (109,126,9047,0,0,0),.inl 3,.inr (26,251,19501,7,17,0),.inl 5,
    .inl 3,.inr (127,172,6037,0,0,0),.inl 7,.inl 3,.inl 5,.inl 11,
    .inl 3,.inr (283,403,1240,0,0,0),.inr (54,377,7027,0,0,0),.inl 3,.inl 17,.inl 23,
    .inl 3,.inl 13,.inl 5,.inl 3,.inl 7,.inr (63,180,13963,6,5,8),
    .inl 3,.inl 5,.inr (163,613,1638,0,0,0),.inl 3,.inl 19,.inl 7,
    .inl 3,.inr (139,196,6343,0,0,0),.inl 13,.inl 3,.inr (62,281,10243,0,0,0),.inl 5,
    .inl 3,.inr (71,392,6619,0,0,0),.inr (151,285,4326,0,0,0),.inl 3,.inl 5,.inr (108,304,5851,0,0,0),
    .inl 3,.inl 7,.inl 11,.inl 3,.inr (547,586,631,0,0,0),.inl 19,
    .inl 3,.inr (163,592,2161,0,0,0),.inl 5,.inl 3,.inr (23,182,51343,7,11,9),.inr (72,325,9277,0,0,0),
    .inl 3,.inl 5,.inr (101,234,9463,0,0,0),.inl 3,.inl 13,.inr (63,204,17923,7,5,0),
    .inl 3,.inr (97,616,3931,0,0,0),.inr (103,342,6733,0,0,0),.inl 3,.inl 7,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_312_390 : span 3 312 390 := by
  apply part [
    .inl 3,.inl 17,.inr (307,433,1890,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (35,128,58789,7,151,0),.inr (107,1423,1746,0,0,0),.inl 3,.inr (211,646,1987,0,0,0),.inl 11,
    .inl 3,.inr (169,361,4564,0,0,0),.inl 5,.inl 3,.inr (47,182,33457,7,43,0),.inr (20,99,145861,8,163,0),
    .inl 3,.inl 5,.inl 23,.inl 3,.inl 11,.inr (24,84,151201,8,37,0),
    .inl 3,.inr (13,52,459007,9,7,0),.inl 7,.inl 3,.inr (31,154,66739,8,13,0),.inl 5,
    .inl 3,.inl 13,.inr (90,437,8389,0,0,0),.inl 3,.inl 5,.inl 17,
    .inl 3,.inr (20,35,492103,9,19,0),.inl 19,.inl 3,.inl 7,.inr (59,252,23971,7,43,10),
    .inl 3,.inl 23,.inl 5,.inl 3,.inr (487,718,1063,0,0,0),.inl 7,
    .inl 3,.inl 5,.inr (18,121,176419,8,3,9),.inl 3,.inl 17,.inr (61,684,9439,0,0,0),
    .inl 3,.inl 11,.inr (42,369,26041,7,5,8),.inl 3,.inr (14,53,552793,9,5,0),.inl 5,
    .inl 3,.inl 7,.inr (42,375,26893,7,3,8),.inl 3,.inl 5,.inr (81,364,14713,0,0,0),
    .inl 3,.inr (19,40,579883,9,7,0),.inl 7,.inl 3,.inl 13,.inr (144,496,6367,0,0,0),
    .inl 3,.inr (4,193,598303,9,5,0),.inl 5,.inl 3,.inl 19,.inl 11]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_390_468 : span 3 390 468 := by
  apply part [
    .inl 3,.inl 5,.inr (151,666,4847,0,0,0),.inl 3,.inl 7,.inl 13,
    .inl 3,.inr (199,628,4051,0,0,0),.inl 17,.inl 3,.inl 11,.inl 5,
    .inl 3,.inr (247,379,5656,0,0,0),.inr (97,930,5913,0,0,0),.inl 3,.inl 5,.inl 19,
    .inl 3,.inr (229,421,5740,0,0,0),.inr (137,751,5418,0,0,0),.inl 3,.inr (14,59,684757,9,827,0),.inr (211,1087,2484,0,0,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (2,419,704761,9,29,0),.inl 29,
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 23,.inr (71,1548,5647,0,0,0),
    .inl 3,.inr (8,107,735307,9,857,0),.inr (18,143,246247,8,7,10),.inl 3,.inr (98,431,15217,0,0,0),.inl 5,
    .inl 3,.inl 11,.inl 13,.inl 3,.inl 5,.inr (252,991,2701,0,0,0),
    .inl 3,.inr (55,304,40897,7,7,0),.inr (42,63,260191,8,17,0),.inl 3,.inr (26,443,60589,7,7,0),.inl 7,
    .inl 3,.inl 19,.inl 5,.inl 3,.inl 29,.inl 17,
    .inl 3,.inl 5,.inr (126,151,39217,7,3,8),.inl 3,.inr (13,70,830833,9,11,0),.inl 11,
    .inl 3,.inl 7,.inr (221,342,10269,0,0,0),.inl 3,.inl 13,.inl 5,
    .inl 3,.inr (157,928,5503,0,0,0),.inl 7,.inl 3,.inl 5,.inr (24,117,292969,9,3,9)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_468_546 : span 3 468 546 := by
  apply part [
    .inl 3,.inr (811,940,1093,0,0,0),.inl 23,.inl 3,.inr (277,463,6622,0,0,0),.inl 13,
    .inl 3,.inr (181,952,5023,0,0,0),.inl 5,.inl 3,.inl 7,.inl 31,
    .inl 3,.inl 5,.inr (126,1541,4657,0,0,0),.inl 3,.inr (130,919,7663,0,0,0),.inl 7,
    .inl 3,.inr (61,112,136501,8,3,9),.inl 11,.inl 3,.inr (206,491,9391,0,0,0),.inl 5,
    .inl 3,.inl 23,.inr (277,390,9009,0,0,0),.inl 3,.inl 5,.inr (403,823,2988,0,0,0),
    .inl 3,.inl 7,.inl 17,.inl 3,.inl 19,.inr (108,1036,9181,0,0,0),
    .inl 3,.inr (73,1012,14071,0,0,0),.inl 5,.inl 3,.inr (14,509,148483,8,3,9),.inr (20,153,347821,9,5,10),
    .inl 3,.inl 5,.inl 13,.inl 3,.inr (103,1567,6790,0,0,0),.inr (228,1806,2677,0,0,0),
    .inl 3,.inl 17,.inr (18,173,360187,9,41,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (193,439,13624,0,0,0),.inr (30,105,368551,9,11,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (53,140,160969,8,13,0),.inr (54,59,377011,9,7,10),.inl 3,.inl 11,.inr (211,468,12371,0,0,0),
    .inl 3,.inl 29,.inl 5,.inl 3,.inl 13,.inl 23,
    .inl 3,.inl 5,.inr (199,283,22806,0,0,0),.inl 3,.inr (10,109,1191373,10,1091,0),.inr (28,117,398581,9,37,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_546_624 : span 3 546 624 := by
  apply part [
    .inl 3,.inr (8,137,1204507,10,7,0),.inl 7,.inl 3,.inr (266,2117,2383,0,0,0),.inl 5,
    .inl 3,.inr (277,967,5092,0,0,0),.inl 11,.inl 3,.inl 5,.inr (63,372,59467,7,3,8),
    .inl 3,.inl 19,.inr (187,2286,3313,0,0,0),.inl 3,.inl 7,.inr (504,769,3713,0,0,0),
    .inl 3,.inl 11,.inl 5,.inl 3,.inl 17,.inl 7,
    .inl 3,.inl 5,.inl 31,.inl 3,.inr (361,1150,3673,0,0,0),.inr (313,384,12753,0,0,0),
    .inl 3,.inl 13,.inl 19,.inl 3,.inr (14,83,1353733,10,5,0),.inl 5,
    .inl 3,.inl 7,.inr (63,390,65353,7,3,9),.inl 3,.inl 5,.inl 11,
    .inl 3,.inr (20,59,1395943,10,7,0),.inl 7,.inl 3,.inr (14,593,201451,8,37,0),.inl 29,
    .inl 3,.inr (8,149,1424443,10,5,0),.inl 5,.inl 3,.inl 11,.inr (63,400,68743,8,37,0),
    .inl 3,.inl 5,.inl 17,.inl 3,.inl 7,.inr (101,252,70123,8,5,0),
    .inl 3,.inr (19,64,1482307,10,23,0),.inl 23,.inl 3,.inr (47,494,78787,8,5,0),.inl 5,
    .inl 3,.inr (28,307,215953,8,13,0),.inr (555,1051,3198,0,0,0),.inl 3,.inl 5,.inr (457,1117,3708,0,0,0),
    .inl 3,.inl 17,.inl 11,.inl 3,.inl 29,.inr (156,1752,7129,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_624_702 : span 3 624 702 := by
  apply part [
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (937,1258,1693,0,0,0),.inl 13,
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 31,.inl 19,
    .inl 3,.inr (44,377,125539,8,311,0),.inr (229,2383,3834,0,0,0),.inl 3,.inr (421,641,7826,0,0,0),.inl 5,
    .inl 3,.inr (127,1288,13093,0,0,0),.inr (613,907,3870,0,0,0),.inl 3,.inl 5,.inr (81,336,80167,8,73,0),
    .inl 3,.inr (997,1300,1699,0,0,0),.inr (342,2293,2821,0,0,0),.inl 3,.inr (62,653,55147,7,67,11),.inl 7,
    .inl 3,.inl 13,.inl 5,.inl 3,.inr (158,659,22039,0,0,0),.inr (132,1110,15733,0,0,0),
    .inl 3,.inl 5,.inr (306,2707,2821,0,0,0),.inl 3,.inl 11,.inl 31,
    .inl 3,.inl 7,.inl 13,.inl 3,.inl 17,.inl 5,
    .inl 3,.inl 19,.inl 7,.inl 3,.inl 5,.inl 23,
    .inl 3,.inr (65,272,142591,8,293,0),.inl 29,.inl 3,.inr (577,683,6482,0,0,0),.inl 37,
    .inl 3,.inr (28,49,1886503,10,5,0),.inl 5,.inl 3,.inl 7,.inr (260,1449,6991,0,0,0),
    .inl 3,.inl 5,.inl 19,.inl 3,.inl 13,.inl 7,
    .inl 3,.inl 11,.inr (233,3258,3607,0,0,0),.inl 3,.inl 23,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_702_780 : span 3 702 780 := by
  apply part [
    .inl 3,.inr (56,176,283813,9,37,0),.inl 17,.inl 3,.inl 5,.inl 13,
    .inl 3,.inl 7,.inr (79,378,96493,8,5,0),.inl 3,.inr (31,46,2037757,10,1427,0),.inr (751,907,4284,0,0,0),
    .inl 3,.inr (104,179,158071,8,7,0),.inl 5,.inl 3,.inr (719,1274,3253,0,0,0),.inl 11,
    .inl 3,.inl 5,.inr (18,241,698419,9,11,0),.inl 3,.inr (551,1085,5110,0,0,0),.inr (308,2719,3663,0,0,0),
    .inl 3,.inl 31,.inr (283,702,15633,0,0,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inl 13,.inr (823,877,4410,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (37,280,313549,9,23,0),.inr (19,234,733591,9,367,0),.inl 3,.inr (2,743,2212657,10,1487,0),.inr (144,589,38923,0,0,0),
    .inl 3,.inr (532,541,11563,0,0,0),.inl 5,.inl 3,.inr (199,1498,11299,0,0,0),.inl 19,
    .inl 3,.inl 5,.inl 11,.inl 3,.inr (151,2623,8710,0,0,0),.inl 17,
    .inl 3,.inl 37,.inl 7,.inl 3,.inr (14,761,331579,9,7,10),.inl 5,
    .inl 3,.inl 11,.inr (153,570,41149,0,0,0),.inl 3,.inl 5,.inl 29,
    .inl 3,.inl 23,.inr (257,666,21463,0,0,0),.inl 3,.inl 7,.inr (108,2107,16333,0,0,0),
    .inl 3,.inr (397,1552,6079,0,0,0),.inl 5,.inl 3,.inr (38,41,2432041,10,7,0),.inl 7]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_780_858 : span 3 780 858 := by
  apply part [
    .inl 3,.inl 5,.inr (379,2161,4698,0,0,0),.inl 3,.inr (163,1090,21823,0,0,0),.inl 11,
    .inl 3,.inl 19,.inr (126,263,118801,8,3,9),.inl 3,.inr (14,113,2507473,10,5,0),.inl 5,
    .inl 3,.inl 7,.inl 37,.inl 3,.inl 5,.inr (271,1204,12483,0,0,0),
    .inl 3,.inr (673,740,8240,0,0,0),.inl 7,.inl 3,.inr (154,1387,19429,0,0,0),.inr (67,72,863497,9,487,0),
    .inl 3,.inr (97,1612,26839,0,0,0),.inl 5,.inl 3,.inr (14,809,374683,9,13,0),.inr (156,2835,9631,0,0,0),
    .inl 3,.inl 5,.inr (271,774,20533,0,0,0),.inl 3,.inl 7,.inl 23,
    .inl 3,.inr (409,1291,8308,0,0,0),.inl 11,.inl 3,.inl 31,.inl 5,
    .inl 3,.inl 17,.inl 13,.inl 3,.inl 5,.inr (24,207,915769,9,17,0),
    .inl 3,.inl 11,.inr (313,421,34902,0,0,0),.inl 3,.inr (182,1547,16453,0,0,0),.inr (36,139,929077,9,149,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inl 23,.inl 41,
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 19,.inr (487,611,16308,0,0,0),
    .inl 3,.inr (229,1696,12583,0,0,0),.inr (283,2389,7254,0,0,0),.inl 3,.inl 13,.inl 5,
    .inl 3,.inr (28,61,2922391,10,29,0),.inl 29,.inl 3,.inl 5,.inl 17]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_858_936 : span 3 858 936 := by
  apply part [
    .inl 3,.inr (760,2557,2623,0,0,0),.inr (41,126,990151,9,31,0),.inl 3,.inl 11,.inl 7,
    .inl 3,.inr (433,1372,8761,0,0,0),.inl 5,.inl 3,.inl 37,.inr (180,899,32611,0,0,0),
    .inl 3,.inl 5,.inr (97,378,145417,8,11,0),.inl 3,.inl 17,.inr (72,73,1024921,9,709,0),
    .inl 3,.inl 7,.inr (293,2394,7759,0,0,0),.inl 3,.inl 41,.inl 5,
    .inl 3,.inl 29,.inl 7,.inl 3,.inl 5,.inr (117,592,81013,8,103,0),
    .inl 3,.inl 13,.inr (829,1279,5346,0,0,0),.inl 3,.inr (47,266,456451,9,17,11),.inr (252,1399,16241,0,0,0),
    .inl 3,.inl 11,.inl 5,.inl 3,.inl 7,.inr (63,600,154543,8,5,9),
    .inl 3,.inl 5,.inl 13,.inl 3,.inr (10,181,3281533,10,7,0),.inl 7,
    .inl 3,.inl 23,.inl 17,.inl 3,.inr (806,911,8251,0,0,0),.inl 5,
    .inl 3,.inl 31,.inr (798,1201,6405,0,0,0),.inl 3,.inl 5,.inl 11,
    .inl 3,.inl 7,.inl 19,.inl 3,.inr (26,71,3413257,10,43,0),.inl 43,
    .inl 3,.inl 17,.inl 5,.inl 3,.inl 11,.inr (31,180,1155061,10,17,0),
    .inl 3,.inl 5,.inr (349,3331,5598,0,0,0),.inl 3,.inr (187,3187,10990,0,0,0),.inr (463,532,26676,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_936_1014 : span 3 936 1014 := by
  apply part [
    .inl 3,.inr (67,1708,57787,0,0,0),.inr (18,313,1177507,10,19,12),.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (73,1888,48907,0,0,0),.inl 31,.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (247,700,39733,0,0,0),.inl 11,.inl 3,.inr (494,953,14731,0,0,0),.inl 23,
    .inl 3,.inr (239,2072,14137,0,0,0),.inl 5,.inl 3,.inl 19,.inl 17,
    .inl 3,.inl 5,.inl 41,.inl 3,.inr (10,193,3730693,10,1931,0),.inr (117,644,95857,8,5,0),
    .inl 3,.inl 13,.inl 7,.inl 3,.inl 29,.inl 5,
    .inl 3,.inr (76,487,200029,8,7,0),.inr (195,2370,16069,0,0,0),.inl 3,.inl 5,.inl 19,
    .inl 3,.inl 37,.inl 13,.inl 3,.inl 7,.inl 11,
    .inl 3,.inr (29,68,3894703,10,5,0),.inl 5,.inl 3,.inr (598,3139,4129,0,0,0),.inl 7,
    .inl 3,.inl 5,.inr (342,1873,12247,0,0,0),.inl 3,.inl 11,.inr (72,83,1324681,10,103,0),
    .inl 3,.inr (28,499,570001,9,13,0),.inr (666,3121,3843,0,0,0),.inl 3,.inr (143,1442,38971,0,0,0),.inl 5,
    .inl 3,.inl 7,.inr (195,2814,14821,0,0,0),.inl 3,.inl 5,.inr (331,4099,6048,0,0,0),
    .inl 3,.inl 43,.inl 7,.inl 3,.inr (1013,1951,4214,0,0,0),.inr (36,169,1372957,10,479,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1014_1092 : span 3 1014 1092 := by
  apply part [
    .inl 3,.inl 19,.inl 5,.inl 3,.inr (686,1019,12127,0,0,0),.inl 13,
    .inl 3,.inl 5,.inl 23,.inl 3,.inl 7,.inr (532,1279,12717,0,0,0),
    .inl 3,.inl 11,.inl 29,.inl 3,.inr (494,1031,17239,0,0,0),.inl 5,
    .inl 3,.inr (47,308,611833,9,257,0),.inl 19,.inl 3,.inl 5,.inl 31,
    .inl 3,.inr (260,4099,8456,0,0,0),.inr (347,1638,15901,0,0,0),.inl 3,.inr (149,854,71437,0,0,0),.inr (117,696,111949,8,11,10),
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (554,1049,15913,0,0,0),.inl 11,
    .inl 3,.inl 5,.inl 7,.inl 3,.inr (70,211,636919,9,5,10),.inr (1116,1117,7568,0,0,0),
    .inl 3,.inl 29,.inl 13,.inl 3,.inl 11,.inl 5,
    .inl 3,.inr (19,112,4534771,11,2129,0),.inr (307,4933,6390,0,0,0),.inl 3,.inl 5,.inr (89,3528,31081,0,0,0),
    .inl 3,.inr (107,260,352771,9,5,10),.inr (153,1806,35617,0,0,0),.inl 3,.inl 19,.inl 7,
    .inl 3,.inr (269,2749,13496,0,0,0),.inl 5,.inl 3,.inl 17,.inr (117,720,119797,8,211,0),
    .inl 3,.inl 5,.inl 11,.inl 3,.inl 13,.inl 41,
    .inl 3,.inl 7,.inr (99,462,226201,8,3,9),.inl 3,.inl 37,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1092_1170 : span 3 1092 1170 := by
  apply part [
    .inl 3,.inl 11,.inl 7,.inl 3,.inl 5,.inl 13,
    .inl 3,.inl 31,.inr (18,367,1618471,10,37,0),.inl 3,.inr (1103,2702,3607,0,0,0),.inl 47,
    .inl 3,.inr (79,364,376891,9,11,0),.inl 5,.inl 3,.inl 7,.inr (63,740,235003,8,3,9),
    .inl 3,.inl 5,.inl 17,.inl 3,.inl 23,.inl 7,
    .inl 3,.inr (364,1333,23071,0,0,0),.inr (234,373,128599,8,59,0),.inl 3,.inr (757,2242,6649,0,0,0),.inl 5,
    .inl 3,.inl 13,.inr (63,750,241393,8,17,0),.inl 3,.inl 5,.inl 37,
    .inl 3,.inl 7,.inl 31,.inl 3,.inr (814,1759,8137,0,0,0),.inr (223,6804,7699,0,0,0),
    .inl 3,.inr (32,71,5168803,11,5,0),.inl 5,.inl 3,.inl 43,.inr (228,5970,8719,0,0,0),
    .inl 3,.inl 5,.inr (127,1026,91801,0,0,0),.inl 3,.inl 29,.inr (463,541,48132,0,0,0),
    .inl 3,.inr (533,2689,8456,0,0,0),.inl 11,.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (4,577,5333791,11,2309,0),.inr (883,2017,6930,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inl 11,.inl 23,.inl 3,.inl 13,.inl 17,
    .inl 3,.inr (77,1484,111127,0,0,0),.inl 5,.inl 3,.inr (14,167,5473261,11,2339,0),.inr (156,1665,49393,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1170_1249 : span 3 1170 1249 := by
  apply part [
    .inl 3,.inl 5,.inr (414,661,47243,0,0,0),.inl 3,.inr (2269,2350,2437,0,0,0),.inl 13,
    .inl 3,.inr (76,1147,150211,8,23,0),.inl 7,.inl 3,.inl 17,.inl 5,
    .inl 3,.inl 23,.inr (90,3397,43597,0,0,0),.inl 3,.inl 5,.inr (99,504,269167,9,151,0),
    .inl 3,.inr (119,620,182953,8,139,0),.inr (397,2718,12541,0,0,0),.inl 3,.inl 7,.inr (252,2803,19303,0,0,0),
    .inl 3,.inr (571,1817,13208,0,0,0),.inl 5,.inl 3,.inr (433,2398,13297,0,0,0),.inl 7,
    .inl 3,.inl 5,.inl 29,.inl 3,.inr (10,241,5815333,11,19,0),.inl 19,
    .inl 3,.inr (151,8176,11437,0,0,0),.inl 41,.inl 3,.inr (173,434,189463,8,5,0),.inl 5,
    .inl 3,.inl 7,.inl 11,.inl 3,.inl 5,.inr (29,252,1980469,10,11,0),
    .inl 3,.inr (67,2440,88969,0,0,0),.inl 7,.inl 3,.inr (182,1223,65827,0,0,0),.inl 31,
    .inl 3,.inl 11,.inl 5,.inl 3,.inr (1229,1946,6217,0,0,0),.inl 23,
    .inl 3,.inl 5,.inr (271,7398,7489,0,0,0),.inl 3,.inl 7,.inr (307,3066,16068,0,0,0),
    .inl 3,.inr (76,619,323053,9,7,0),.inl 37,.inl 3,.inl 13,.inl 5,
    .inl 3,.inl 19,.inl 47,.inl 3,.inl 5,.inl 11,
    .inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1249_1327 : span 3 1249 1327 := by
  apply part [
    .inl 41,.inr (378,1831,22657,0,0,0),.inl 3,.inl 23,.inl 13,.inl 3,
    .inl 7,.inl 5,.inl 3,.inl 11,.inr (577,3673,7560,0,0,0),.inl 3,
    .inl 5,.inl 7,.inl 3,.inr (143,1610,70423,0,0,0),.inl 17,.inl 3,
    .inl 43,.inr (47,162,2149687,10,11,12),.inl 3,.inr (434,1763,21493,0,0,0),.inl 5,.inl 3,
    .inr (163,2548,39877,0,0,0),.inr (510,2113,15405,0,0,0),.inl 3,.inl 5,.inr (247,4473,15132,0,0,0),.inl 3,
    .inl 13,.inl 11,.inl 3,.inl 17,.inl 7,.inl 3,
    .inl 31,.inl 5,.inl 3,.inr (74,1289,179833,8,7,0),.inl 29,.inl 3,
    .inl 5,.inl 13,.inl 3,.inr (703,1249,19810,0,0,0),.inr (193,7776,11617,0,0,0),.inl 3,
    .inl 7,.inl 23,.inl 3,.inl 19,.inl 5,.inl 3,
    .inr (277,1891,33904,0,0,0),.inl 7,.inl 3,.inl 5,.inr (193,7848,11833,0,0,0),.inl 3,
    .inr (131,2060,66721,0,0,0),.inl 43,.inl 3,.inl 37,.inl 11,.inl 3,
    .inr (56,893,365017,9,5,0),.inl 5,.inl 3,.inl 7,.inl 19,.inl 3,
    .inl 5,.inr (162,6223,18397,0,0,0),.inl 3,.inl 11,.inl 7,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1327_1405 : span 3 1327 1405 := by
  apply part [
    .inr (83,224,1008901,9,67,13),.inr (443,774,54829,0,0,0),.inl 3,.inr (22,121,7094233,11,5,0),.inl 5,.inl 3,
    .inl 17,.inr (577,1302,25365,0,0,0),.inl 3,.inl 5,.inr (36,223,2389669,10,17,0),.inl 3,
    .inl 7,.inr (378,2467,20711,0,0,0),.inl 3,.inr (79,442,555589,9,71,0),.inr (487,4951,8064,0,0,0),.inl 3,
    .inr (673,796,36457,0,0,0),.inl 5,.inl 3,.inr (373,2791,18886,0,0,0),.inl 37,.inl 3,
    .inl 5,.inr (143,738,187963,8,127,0),.inl 3,.inr (271,2590,28387,0,0,0),.inr (546,3853,9492,0,0,0),.inl 3,
    .inl 11,.inr (54,151,2465227,10,17,0),.inl 3,.inl 7,.inl 5,.inl 3,
    .inr (31,88,7450171,11,2729,0),.inr (195,2562,40771,0,0,0),.inl 3,.inl 5,.inl 7,.inl 3,
    .inr (140,10823,13591,0,0,0),.inl 13,.inl 3,.inl 41,.inr (643,3919,8244,0,0,0),.inl 3,
    .inr (448,1333,34939,0,0,0),.inl 5,.inl 3,.inl 31,.inl 11,.inl 3,
    .inl 5,.inr (126,461,364717,9,17,11),.inl 3,.inl 17,.inl 47,.inl 3,
    .inr (347,776,79531,0,0,0),.inl 7,.inl 3,.inl 11,.inl 5,.inl 3,
    .inr (41,68,7781311,11,2789,0),.inr (117,930,199807,8,19,0),.inl 3,.inl 5,.inr (233,252,372667,9,37,0),.inl 3,
    .inr (925,4816,4933,0,0,0),.inr (18,467,2619871,10,3,11),.inl 3,.inl 7,.inl 53,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1405_1483 : span 3 1405 1483 := by
  apply part [
    .inl 29,.inl 5,.inl 3,.inr (722,1409,22021,0,0,0),.inl 7,.inl 3,
    .inl 5,.inl 11,.inl 3,.inl 19,.inr (59,144,2676241,10,11,0),.inl 3,
    .inr (709,859,37492,0,0,0),.inl 17,.inl 3,.inr (406,6097,9283,0,0,0),.inl 5,.inl 3,
    .inl 7,.inr (570,5779,7035,0,0,0),.inl 3,.inl 5,.inr (589,4621,8568,0,0,0),.inl 3,
    .inr (143,380,430957,9,79,0),.inl 7,.inl 3,.inl 47,.inl 19,.inl 3,
    .inl 13,.inl 5,.inl 3,.inr (1439,1526,10867,0,0,0),.inl 43,.inl 3,
    .inl 5,.inr (234,1591,64633,0,0,0),.inl 3,.inl 7,.inl 11,.inl 3,
    .inr (181,1744,77023,0,0,0),.inl 13,.inl 3,.inr (1451,2066,8161,0,0,0),.inl 5,.inl 3,
    .inr (196,727,172759,8,7,10),.inl 41,.inl 3,.inl 5,.inr (108,3483,65983,0,0,0),.inl 3,
    .inl 23,.inl 37,.inl 3,.inr (1483,2926,5779,0,0,0),.inl 29,.inl 3,
    .inl 7,.inl 5,.inl 3,.inr (806,1321,23843,0,0,0),.inl 17,.inl 3,
    .inl 5,.inl 7,.inl 3,.inl 13,.inr (41,216,2907721,10,67,0),.inl 3,
    .inr (4,739,8746807,11,11,0),.inl 11,.inl 3,.inr (14,1481,1254619,10,37,0),.inl 5,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1483_1561 : span 3 1483 1561 := by
  apply part [
    .inr (53,56,8817931,11,2969,0),.inr (1026,1597,16005,0,0,0),.inl 3,.inl 5,.inl 13,.inl 3,
    .inl 11,.inl 19,.inl 3,.inl 29,.inl 7,.inl 3,
    .inl 41,.inl 5,.inl 3,.inr (1129,1499,15938,0,0,0),.inr (930,1327,21900,0,0,0),.inl 3,
    .inl 5,.inl 31,.inl 3,.inr (43,70,9069133,11,23,0),.inl 23,.inl 3,
    .inl 7,.inr (503,882,62023,0,0,0),.inl 3,.inr (74,1511,247069,8,7,0),.inl 5,.inl 3,
    .inl 13,.inl 7,.inl 3,.inl 5,.inr (643,4783,9108,0,0,0),.inl 3,
    .inr (20,152,9250723,11,17,0),.inl 17,.inl 3,.inl 11,.inr (127,504,442831,9,53,0),.inl 3,
    .inl 43,.inl 5,.inl 3,.inl 7,.inr (108,595,446323,9,11,11),.inl 3,
    .inl 5,.inr (127,9198,24697,0,0,0),.inl 3,.inl 37,.inl 7,.inl 3,
    .inl 17,.inr (54,171,3161107,10,29,13),.inl 3,.inr (379,3082,25087,0,0,0),.inl 5,.inl 3,
    .inr (817,1669,21616,0,0,0),.inl 11,.inl 3,.inl 5,.inl 19,.inl 3,
    .inl 7,.inl 29,.inl 3,.inl 13,.inr (673,4789,9324,0,0,0),.inl 3,
    .inl 11,.inl 5,.inl 3,.inr (938,1559,20749,0,0,0),.inr (45,208,3247921,10,293,0),.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1561_1639 : span 3 1561 1639 := by
  apply part [
    .inl 5,.inl 53,.inl 3,.inl 31,.inl 13,.inl 3,
    .inr (28,112,9843907,11,43,0),.inl 43,.inl 3,.inl 7,.inl 5,.inl 3,
    .inl 47,.inl 23,.inl 3,.inl 5,.inl 7,.inl 3,
    .inl 29,.inr (306,8587,12043,0,0,0),.inl 3,.inr (62,1583,323647,9,463,0),.inr (54,176,3348577,10,1567,0),.inl 3,
    .inl 19,.inl 5,.inl 3,.inl 11,.inr (117,1060,259537,8,47,12),.inl 3,
    .inl 5,.inr (558,3717,15607,0,0,0),.inl 3,.inr (853,3190,11941,0,0,0),.inl 31,.inl 3,
    .inl 23,.inl 7,.inl 3,.inr (1387,1601,14798,0,0,0),.inl 5,.inl 3,
    .inr (401,1448,56911,0,0,0),.inl 13,.inl 3,.inl 5,.inr (67,1008,492967,9,3,10),.inl 3,
    .inr (23,140,10378063,11,11,0),.inl 11,.inl 3,.inl 7,.inr (433,1147,67788,0,0,0),.inl 3,
    .inl 53,.inl 5,.inl 3,.inl 41,.inl 7,.inl 3,
    .inl 5,.inl 17,.inl 3,.inr (25,130,10572253,11,3251,0),.inr (468,4051,18157,0,0,0),.inl 3,
    .inr (1039,1459,22792,0,0,0),.inr (181,4914,38917,0,0,0),.inl 3,.inl 13,.inl 5,.inl 3,
    .inl 7,.inr (109,630,509653,9,17,0),.inl 3,.inl 5,.inl 29,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1639_1717 : span 3 1639 1717 := by
  apply part [
    .inl 17,.inl 7,.inl 3,.inl 19,.inl 11,.inl 3,
    .inl 37,.inl 5,.inl 3,.inr (97,238,1555243,10,23,0),.inr (220,2205,74149,0,0,0),.inl 3,
    .inl 5,.inr (342,1769,59779,0,0,0),.inl 3,.inl 7,.inr (644,3931,14364,0,0,0),.inl 3,
    .inl 31,.inr (1369,2683,9954,0,0,0),.inl 3,.inr (1753,3322,6301,0,0,0),.inl 5,.inl 3,
    .inr (91,256,1583653,10,73,0),.inr (117,1110,284587,9,19,11),.inl 3,.inl 5,.inl 47,.inl 3,
    .inl 13,.inr (126,557,532333,9,5,0),.inl 3,.inr (602,619,100619,0,0,0),.inl 17,.inl 3,
    .inl 7,.inl 5,.inl 3,.inr (379,3358,29779,0,0,0),.inr (240,8862,17851,0,0,0),.inl 3,
    .inl 5,.inl 7,.inl 3,.inr (70,337,1623859,10,317,0),.inr (1116,1549,22199,0,0,0),.inl 3,
    .inl 11,.inl 31,.inl 3,.inl 17,.inl 5,.inl 3,
    .inr (247,3388,46513,0,0,0),.inr (90,113,3834091,10,17,0),.inl 3,.inl 5,.inl 43,.inl 3,
    .inl 19,.inl 41,.inl 3,.inr (26,131,11611057,11,7,0),.inl 7,.inl 3,
    .inr (28,853,1664569,10,13,0),.inl 5,.inl 3,.inl 13,.inl 11,.inl 3,
    .inl 5,.inl 23,.inl 3,.inl 47,.inr (156,2838,91387,0,0,0),.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1717_1795 : span 3 1717 1795 := by
  apply part [
    .inl 7,.inl 19,.inl 3,.inl 11,.inl 5,.inl 3,
    .inr (8,431,11899051,11,7,0),.inl 7,.inl 3,.inl 5,.inr (54,192,3984769,10,149,0),.inl 3,
    .inr (619,1489,44980,0,0,0),.inr (577,1098,65551,0,0,0),.inl 3,.inr (1733,3571,6734,0,0,0),.inr (323,4284,30169,0,0,0),.inl 3,
    .inl 23,.inl 5,.inl 3,.inl 7,.inl 59,.inl 3,
    .inl 5,.inl 11,.inl 3,.inr (10,349,12190573,11,7,0),.inl 7,.inl 3,
    .inl 13,.inr (198,4187,51673,0,0,0),.inl 3,.inl 31,.inl 5,.inl 3,
    .inl 11,.inr (117,630,587173,9,251,0),.inl 3,.inl 5,.inr (293,5004,29671,0,0,0),.inl 3,
    .inl 7,.inl 13,.inl 3,.inr (787,3526,15811,0,0,0),.inr (229,10584,18133,0,0,0),.inl 3,
    .inr (436,883,114547,0,0,0),.inl 5,.inl 3,.inr (899,4441,11102,0,0,0),.inr (380,2183,53523,0,0,0),.inl 3,
    .inl 5,.inr (54,197,4194919,10,223,0),.inl 3,.inl 53,.inl 11,.inl 3,
    .inr (28,127,12655807,11,3557,0),.inr (558,593,136237,0,0,0),.inl 3,.inl 7,.inl 5,.inl 3,
    .inl 43,.inr (255,5838,30589,0,0,0),.inl 3,.inl 5,.inl 7,.inl 3,
    .inr (601,3049,25060,0,0,0),.inr (199,1026,225289,8,7,10),.inl 3,.inl 17,.inl 37,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1795_1874 : span 3 1795 1874 := by
  apply part [
    .inr (56,449,1844749,10,53,0),.inl 5,.inl 3,.inl 59,.inl 13,.inl 3,
    .inl 5,.inr (601,882,88531,0,0,0),.inl 3,.inl 23,.inr (43,252,4352461,11,7,12),.inl 3,
    .inr (247,3616,52981,0,0,0),.inl 7,.inl 3,.inr (919,1811,28574,0,0,0),.inl 5,.inl 3,
    .inl 19,.inr (1873,2347,10890,0,0,0),.inl 3,.inl 5,.inr (101,756,630067,9,293,0),.inl 3,
    .inl 11,.inr (234,607,340387,9,5,0),.inl 3,.inl 7,.inl 41,.inl 3,
    .inl 13,.inl 5,.inl 3,.inr (59,1178,704839,9,23,0),.inl 7,.inl 3,
    .inl 5,.inl 19,.inl 3,.inr (10,367,13479913,11,3671,0),.inr (1993,1998,12444,0,0,0),.inl 3,
    .inr (28,919,1932001,10,89,0),.inl 13,.inl 3,.inl 29,.inl 5,.inl 3,
    .inl 7,.inr (1230,2709,15091,0,0,0),.inl 3,.inl 5,.inr (176,1197,239851,8,31,0),.inl 3,
    .inr (740,3433,19955,0,0,0),.inl 7,.inl 3,.inl 11,.inr (103,108,4586797,11,29,0),.inl 3,
    .inl 47,.inl 5,.inl 3,.inr (143,182,1976383,10,127,0),.inl 61,.inl 3,
    .inl 5,.inr (117,1242,356263,9,5,10),.inl 3,.inl 7,.inr (252,311,663763,9,5,0),.inl 3,
    .inl 37,.inr (2017,2311,11214,0,0,0),.inl 3,.inl 19,.inl 5,.inl 3,
    .inl 23]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1874_1952 : span 3 1874 1952 := by
  apply part [
    .inl 11,.inl 3,.inl 5,.inl 13,.inl 3,.inr (560,7297,13019,0,0,0),
    .inl 53,.inl 3,.inr (1543,3766,9199,0,0,0),.inr (1368,2287,17113,0,0,0),.inl 3,.inl 7,
    .inl 5,.inl 3,.inr (1889,2503,11414,0,0,0),.inl 19,.inl 3,.inl 5,
    .inl 7,.inl 3,.inl 17,.inr (2131,2251,11376,0,0,0),.inl 3,.inr (1579,3796,9133,0,0,0),
    .inl 29,.inl 3,.inr (98,1901,295237,9,5,0),.inl 5,.inl 3,.inl 13,
    .inl 37,.inl 3,.inl 5,.inl 11,.inl 3,.inr (191,740,394699,9,7,0),
    .inr (49,234,4873051,11,11,0),.inl 3,.inl 43,.inl 7,.inl 3,.inr (479,2408,48823,0,0,0),
    .inl 5,.inl 3,.inl 11,.inl 23,.inl 3,.inl 5,
    .inr (641,8923,9954,0,0,0),.inl 3,.inr (110,455,1141081,10,7,11),.inr (163,11556,30367,0,0,0),.inl 3,.inl 7,
    .inl 17,.inl 3,.inr (86,1931,347131,9,41,0),.inl 5,.inl 3,.inl 53,
    .inl 7,.inl 3,.inl 5,.inr (684,5281,16133,0,0,0),.inl 3,.inr (40,97,15066043,11,11,0),
    .inl 11,.inl 3,.inl 13,.inr (144,3969,102913,0,0,0),.inl 3,.inl 17,
    .inl 5,.inl 3,.inl 7,.inl 47,.inl 3,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_1952_2030 : span 3 1952 2030 := by
  apply part [
    .inr (42,279,5089519,11,5,12),.inl 3,.inr (713,6290,13339,0,0,0),.inl 7,.inl 3,.inr (308,5429,35941,0,0,0),
    .inr (653,774,119089,0,0,0),.inl 3,.inr (74,3551,229759,0,0,0),.inl 5,.inl 3,.inr (491,728,169681,0,0,0),
    .inr (465,5502,23743,0,0,0),.inl 3,.inl 5,.inl 31,.inl 3,.inl 7,
    .inr (73,1134,740533,9,5,0),.inl 3,.inr (1973,3086,10099,0,0,0),.inl 11,.inl 3,.inl 59,
    .inl 5,.inl 3,.inl 37,.inl 17,.inl 3,.inl 5,
    .inr (18,661,5247019,11,7,12),.inl 3,.inl 11,.inl 29,.inl 3,.inl 41,
    .inl 23,.inl 3,.inl 7,.inl 5,.inl 3,.inr (4,997,15916111,11,13,0),
    .inl 13,.inl 3,.inl 5,.inl 7,.inl 3,.inr (380,1400,120391,0,0,0),
    .inr (414,9599,16141,0,0,0),.inl 3,.inr (26,2003,1235389,10,19,12),.inl 19,.inl 3,.inr (221,1652,177013,0,0,0),
    .inl 5,.inl 3,.inr (829,4018,19489,0,0,0),.inr (67,180,5390821,11,11,0),.inl 3,.inl 5,
    .inr (1098,3373,17633,0,0,0),.inl 3,.inl 29,.inl 37,.inl 3,.inl 11,
    .inl 7,.inl 3,.inl 13,.inl 5,.inl 3,.inr (176,1541,244753,0,0,0),
    .inr (54,225,5471551,11,97,0),.inl 3,.inl 5,.inr (546,10452,11701,0,0,0),.inl 3,.inl 31]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2030_2108 : span 3 2030 2108 := by
  apply part [
    .inl 17,.inl 3,.inl 7,.inl 13,.inl 3,.inr (509,6283,21128,0,0,0),
    .inl 5,.inl 3,.inr (146,2039,227977,0,0,0),.inl 7,.inl 3,.inl 5,
    .inl 61,.inl 3,.inr (409,5590,29947,0,0,0),.inr (341,9756,20611,0,0,0),.inl 3,.inl 17,
    .inr (126,683,800281,9,5,11),.inl 3,.inl 11,.inl 5,.inl 3,.inl 7,
    .inr (798,3259,26715,0,0,0),.inl 3,.inl 5,.inl 23,.inl 3,.inl 13,
    .inl 7,.inl 3,.inr (1946,2063,17509,0,0,0),.inr (43,288,5684257,11,5,12),.inl 3,.inr (1033,2833,24124,0,0,0),
    .inl 5,.inl 3,.inr (14,2069,2447923,10,727,0),.inl 41,.inl 3,.inl 5,
    .inl 11,.inl 3,.inl 7,.inr (228,7266,43237,0,0,0),.inl 3,.inr (4,1039,17284807,12,4157,0),
    .inr (198,1953,186037,0,0,0),.inl 3,.inl 23,.inl 5,.inl 3,.inl 11,
    .inl 43,.inl 3,.inl 5,.inr (348,1548,135283,0,0,0),.inl 3,.inl 37,
    .inl 47,.inl 3,.inl 53,.inl 59,.inl 3,.inl 7,
    .inl 5,.inl 3,.inl 13,.inr (42,300,5884201,11,37,0),.inl 3,.inl 5,
    .inl 7,.inl 3,.inr (421,12670,13999,0,0,0),.inl 11,.inl 3,.inr (31,136,17787307,12,4217,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2108_2186 : span 3 2108 2186 := by
  apply part [
    .inr (1291,4597,12654,0,0,0),.inl 3,.inl 41,.inl 5,.inl 3,.inr (151,532,941509,9,463,0),
    .inr (601,9931,12690,0,0,0),.inl 3,.inl 5,.inl 19,.inl 3,.inr (496,3445,44641,0,0,0),
    .inr (101,126,6002431,11,1019,0),.inl 3,.inl 31,.inl 7,.inl 3,.inr (1063,3361,21532,0,0,0),
    .inl 5,.inl 3,.inr (2,2129,18143341,12,4259,0),.inr (71,180,6053461,11,7,12),.inl 3,.inl 5,
    .inl 17,.inl 3,.inr (331,4270,55123,0,0,0),.inr (117,1424,468277,9,5,0),.inl 3,.inl 7,
    .inl 11,.inl 3,.inr (1891,2141,19406,0,0,0),.inl 5,.inl 3,.inr (823,4288,22357,0,0,0),
    .inl 7,.inl 3,.inl 5,.inr (72,179,6156169,11,3,12),.inl 3,.inl 11,
    .inl 13,.inl 3,.inl 59,.inl 31,.inl 3,.inl 19,
    .inl 5,.inl 3,.inl 7,.inl 29,.inl 3,.inl 5,
    .inr (1033,6043,12978,0,0,0),.inl 3,.inl 61,.inl 7,.inl 3,.inr (271,14224,21163,0,0,0),
    .inr (703,8929,13014,0,0,0),.inl 3,.inl 43,.inl 5,.inl 3,.inr (1087,1204,62851,0,0,0),
    .inl 19,.inl 3,.inl 5,.inr (99,132,6329269,11,7,12),.inl 3,.inl 7,
    .inr (126,727,906673,9,5,0),.inl 3,.inl 11,.inl 17,.inl 3,.inr (1093,2524,30313,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2186_2264 : span 3 2186 2264 := by
  apply part [
    .inl 5,.inl 3,.inl 29,.inl 13,.inl 3,.inl 5,
    .inl 41,.inl 3,.inr (439,490,393577,9,37,0),.inl 23,.inl 3,.inr (157,364,1487539,10,79,0),
    .inl 53,.inl 3,.inl 7,.inl 5,.inl 3,.inr (29,152,19443691,12,11,0),
    .inl 11,.inl 3,.inl 5,.inl 7,.inl 3,.inr (91,340,2792809,10,11,12),
    .inr (1206,4603,15587,0,0,0),.inl 3,.inl 19,.inl 43,.inl 3,.inl 11,
    .inl 5,.inl 3,.inl 23,.inr (37,360,6575641,11,433,0),.inl 3,.inl 5,
    .inr (798,9243,11923,0,0,0),.inl 3,.inr (89,3350,295759,0,0,0),.inl 61,.inl 3,.inr (557,1933,82232,0,0,0),
    .inl 7,.inl 3,.inr (97,322,2846119,10,479,0),.inl 5,.inl 3,.inl 41,
    .inl 17,.inl 3,.inl 5,.inl 11,.inl 3,.inr (709,2179,58240,0,0,0),
    .inr (283,13446,23677,0,0,0),.inl 3,.inl 7,.inl 67,.inl 3,.inr (2797,4492,7219,0,0,0),
    .inl 5,.inl 3,.inl 11,.inl 7,.inl 3,.inl 5,
    .inr (234,751,520963,9,433,0),.inl 3,.inl 13,.inr (47,288,6790561,11,17,0),.inl 3,.inr (1129,2044,39937,0,0,0),
    .inr (251,378,972661,9,11,0),.inl 3,.inr (1093,1843,45934,0,0,0),.inl 5,.inl 3,.inl 7]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2264_2342 : span 3 2264 2342 := by
  apply part [
    .inl 23,.inl 3,.inl 5,.inl 13,.inl 3,.inl 19,
    .inl 7,.inl 3,.inr (2273,2702,15307,0,0,0),.inr (36,379,6899317,11,11,0),.inl 3,.inl 29,
    .inl 5,.inl 3,.inl 47,.inr (665,2257,63216,0,0,0),.inl 3,.inl 5,
    .inr (342,761,366001,9,11,0),.inl 3,.inl 7,.inl 17,.inl 3,.inl 23,
    .inl 19,.inl 3,.inr (691,4582,30403,0,0,0),.inl 5,.inl 3,.inl 13,
    .inr (255,6858,55333,0,0,0),.inl 3,.inl 5,.inr (36,383,7045669,11,563,0),.inl 3,.inl 43,
    .inr (91,1062,1009153,9,5,0),.inl 3,.inl 17,.inl 11,.inl 3,.inl 7,
    .inl 5,.inl 3,.inl 31,.inr (1987,3583,13860,0,0,0),.inl 3,.inl 5,
    .inl 7,.inl 3,.inl 11,.inl 41,.inl 3,.inr (817,3172,38473,0,0,0),
    .inr (18,773,7174987,11,41,14),.inl 3,.inr (727,2926,47053,0,0,0),.inl 5,.inl 3,.inr (83,3416,354391,9,41,0),
    .inr (463,1147,189450,0,0,0),.inl 3,.inl 5,.inr (439,6111,37648,0,0,0),.inl 3,.inl 59,
    .inr (1554,7639,8541,0,0,0),.inl 3,.inl 13,.inl 7,.inl 3,.inr (112,2044,445747,9,5,0),
    .inl 5,.inl 3,.inr (254,2339,172423,0,0,0),.inl 31,.inl 3,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2342_2420 : span 3 2342 2420 := by
  apply part [
    .inl 43,.inl 3,.inr (2203,4690,9991,0,0,0),.inl 13,.inl 3,.inl 7,
    .inl 37,.inl 3,.inr (914,2351,48409,0,0,0),.inl 5,.inl 3,.inl 17,
    .inl 7,.inl 3,.inl 5,.inl 53,.inl 3,.inr (59,80,22292563,12,4721,0),
    .inr (787,9103,14706,0,0,0),.inl 3,.inl 29,.inr (504,2683,78209,0,0,0),.inl 3,.inr (28,169,22406023,12,5,0),
    .inl 5,.inl 3,.inl 7,.inl 11,.inl 3,.inl 5,
    .inl 47,.inl 3,.inr (25,190,22576753,12,7,0),.inl 7,.inl 3,.inl 67,
    .inr (61,234,7550947,11,17,0),.inl 3,.inl 11,.inl 5,.inl 3,.inl 19,
    .inl 13,.inl 3,.inl 5,.inl 17,.inl 3,.inl 7,
    .inr (797,1813,75726,0,0,0),.inl 3,.inr (26,2393,1763089,10,11,0),.inr (63,228,7646437,11,17,13),.inl 3,.inr (599,5647,32552,0,0,0),
    .inl 5,.inl 3,.inr (1147,2399,40166,0,0,0),.inr (45,320,7684801,11,167,0),.inl 3,.inl 5,
    .inl 11,.inl 3,.inl 17,.inr (401,3276,84871,0,0,0),.inl 3,.inr (1291,4816,17977,0,0,0),
    .inl 61,.inl 3,.inl 7,.inl 5,.inl 3,.inl 11,
    .inr (345,6846,47737,0,0,0),.inl 3,.inl 5,.inl 7,.inl 3,.inl 47]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2420_2499 : span 3 2420 2499 := by
  apply part [
    .inl 29,.inl 3,.inl 37,.inl 13,.inl 3,.inl 23,
    .inl 5,.inl 3,.inl 43,.inr (2077,3793,14580,0,0,0),.inl 3,.inl 5,
    .inl 31,.inl 3,.inr (487,2470,96079,0,0,0),.inl 11,.inl 3,.inr (53,92,23790007,12,7,0),
    .inl 7,.inl 3,.inl 19,.inl 5,.inl 3,.inr (47,104,23907211,12,67,0),
    .inl 67,.inl 3,.inl 5,.inl 59,.inl 3,.inl 13,
    .inr (1129,1333,78318,0,0,0),.inl 3,.inl 7,.inr (409,4788,60409,0,0,0),.inl 3,.inl 17,
    .inl 5,.inl 3,.inr (1814,2459,26683,0,0,0),.inl 7,.inl 3,.inl 5,
    .inl 13,.inl 3,.inr (170,1073,657289,9,7,0),.inr (331,13716,26441,0,0,0),.inl 3,.inr (617,9337,20888,0,0,0),
    .inl 11,.inl 3,.inr (353,8209,41678,0,0,0),.inl 5,.inl 3,.inl 7,
    .inr (1429,1806,47025,0,0,0),.inl 3,.inl 5,.inr (59,252,8192269,11,2243,0),.inl 3,.inl 11,
    .inl 7,.inl 3,.inr (191,1274,503593,9,733,0),.inr (1033,1242,95628,0,0,0),.inl 3,.inr (44,113,24735703,12,5,0),
    .inl 5,.inl 3,.inl 13,.inl 17,.inl 3,.inl 5,
    .inr (277,3618,123757,0,0,0),.inl 3,.inl 7,.inr (156,672,1187383,10,5,0),.inl 3,.inl 19,
    .inr (49,306,8331667,11,569,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2499_2577 : span 3 2499 2577 := by
  apply part [
    .inl 3,.inr (61,82,25035013,12,5,0),.inl 5,.inl 3,.inr (112,313,3585013,10,13,12),.inr (167,14130,53323,0,0,0),
    .inl 3,.inl 5,.inl 29,.inl 3,.inr (740,7489,22841,0,0,0),.inr (589,3402,63247,0,0,0),
    .inl 3,.inl 11,.inl 47,.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (22,229,25396561,12,71,0),.inl 71,.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (1429,2551,35350,0,0,0),.inl 31,.inl 3,.inl 13,.inr (281,5886,78283,0,0,0),
    .inl 3,.inl 61,.inl 5,.inl 3,.inl 37,.inl 11,
    .inl 3,.inl 5,.inr (1609,2961,27468,0,0,0),.inl 3,.inr (199,5080,129757,0,0,0),.inl 13,
    .inl 3,.inr (2,2543,25882657,12,7,0),.inl 7,.inl 3,.inl 11,.inl 5,
    .inl 3,.inr (829,2549,62738,0,0,0),.inr (787,3285,51340,0,0,0),.inl 3,.inl 5,.inr (126,851,1242217,10,17,0),
    .inl 3,.inl 19,.inr (71,216,8715961,11,37,0),.inl 3,.inl 7,.inr (126,853,1248061,10,167,0),
    .inl 3,.inl 47,.inl 5,.inl 3,.inl 23,.inl 7,
    .inl 3,.inl 5,.inl 11,.inl 3,.inl 53,.inl 37,
    .inl 3,.inr (83,434,3785251,10,7,12),.inl 19,.inl 3,.inr (1036,7912,16693,0,0,0),.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2577_2655 : span 3 2577 2655 := by
  apply part [
    .inl 3,.inl 7,.inl 13,.inl 3,.inl 5,.inr (42,369,8901019,11,17,0),
    .inl 3,.inr (1457,6710,14143,0,0,0),.inl 7,.inl 3,.inl 31,.inr (342,863,470653,9,17,0),
    .inl 3,.inl 71,.inl 5,.inl 3,.inr (28,1297,3847273,10,97,0),.inl 29,
    .inl 3,.inl 5,.inr (36,433,9004669,11,163,0),.inl 3,.inl 7,.inl 11,
    .inl 3,.inl 41,.inr (1302,6708,16183,0,0,0),.inl 3,.inl 13,.inl 5,
    .inl 3,.inl 17,.inl 23,.inl 3,.inl 5,.inr (234,2479,246187,0,0,0),
    .inl 3,.inr (70,523,3909799,10,23,0),.inr (496,6867,42073,0,0,0),.inl 3,.inr (187,2212,347233,0,0,0),.inl 13,
    .inl 3,.inl 7,.inl 5,.inl 3,.inl 29,.inl 59,
    .inl 3,.inl 5,.inl 7,.inl 3,.inr (980,3343,44447,0,0,0),.inl 19,
    .inl 3,.inl 23,.inl 11,.inl 3,.inr (659,5851,38024,0,0,0),.inl 5,
    .inl 3,.inr (4177,5278,6673,0,0,0),.inr (156,1320,715237,9,3,10),.inl 3,.inl 5,.inl 17,
    .inl 3,.inl 11,.inl 67,.inl 3,.inr (331,2896,155047,0,0,0),.inl 7,
    .inl 3,.inr (154,241,4018159,10,29,0),.inl 5,.inl 3,.inr (412,1327,273697,0,0,0),.inl 47]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2655_2733 : span 3 2655 2733 := by
  apply part [
    .inl 3,.inl 5,.inl 13,.inl 3,.inl 17,.inr (18,887,9446551,11,7,12),
    .inl 3,.inl 7,.inl 73,.inl 3,.inr (52,1333,2188171,10,11,12),.inl 5,
    .inl 3,.inl 19,.inl 7,.inl 3,.inl 5,.inr (81,198,9531919,11,41,0),
    .inl 3,.inr (50,107,28638553,12,53,0),.inl 53,.inl 3,.inl 11,.inl 23,
    .inl 3,.inl 31,.inl 5,.inl 3,.inl 7,.inl 41,
    .inl 3,.inl 5,.inl 19,.inl 3,.inr (860,3721,48689,0,0,0),.inl 7,
    .inl 3,.inr (14,2693,4146451,10,3,11),.inl 17,.inl 3,.inr (337,1168,398491,9,17,11),.inl 5,
    .inl 3,.inr (434,2699,134353,0,0,0),.inl 11,.inl 3,.inl 5,.inr (306,1007,513001,9,19,11),
    .inl 3,.inl 7,.inr (99,1148,1395523,10,5,0),.inl 3,.inr (104,677,2257639,10,19,12),.inr (1009,1806,87327,0,0,0),
    .inl 3,.inl 11,.inl 5,.inl 3,.inl 61,.inr (1069,9199,16290,0,0,0),
    .inl 3,.inl 5,.inr (1404,4651,24613,0,0,0),.inl 3,.inr (1753,2240,41021,0,0,0),.inr (907,1638,108541,0,0,0),
    .inl 3,.inl 13,.inr (227,2664,267541,0,0,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inl 53,.inl 43,.inl 3,.inl 5,.inl 7]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2733_2811 : span 3 2733 2811 := by
  apply part [
    .inl 3,.inr (547,14770,20269,0,0,0),.inl 13,.inl 3,.inr (1531,5476,19597,0,0,0),.inr (1577,2647,39402,0,0,0),
    .inl 3,.inr (1387,2741,43358,0,0,0),.inl 5,.inl 3,.inl 11,.inl 17,
    .inl 3,.inl 5,.inl 23,.inl 3,.inr (25,220,30266503,12,5501,0),.inr (131,7686,165511,0,0,0),
    .inl 3,.inr (314,2753,193201,0,0,0),.inl 7,.inl 3,.inl 37,.inl 5,
    .inl 3,.inr (1789,5518,17029,0,0,0),.inr (437,9360,41143,0,0,0),.inl 3,.inl 5,.inr (378,6037,73987,0,0,0),
    .inl 3,.inr (79,4690,456679,9,11,0),.inl 11,.inl 3,.inl 7,.inl 29,
    .inl 3,.inl 23,.inl 5,.inl 3,.inl 31,.inl 7,
    .inl 3,.inl 5,.inr (36,463,10295269,11,37,0),.inl 3,.inl 67,.inr (103,162,10317511,11,131,0),
    .inl 3,.inl 19,.inr (144,812,1477111,10,17,0),.inl 3,.inr (199,364,2389531,10,1367,0),.inl 5,
    .inl 3,.inl 7,.inr (1123,1321,117180,0,0,0),.inl 3,.inl 5,.inl 37,
    .inl 3,.inr (739,5590,42307,0,0,0),.inl 7,.inl 3,.inl 29,.inl 11,
    .inl 3,.inl 13,.inl 5,.inl 3,.inl 71,.inl 31,
    .inl 3,.inl 5,.inl 41,.inl 3,.inl 7,.inr (126,937,1505893,10,5,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2811_2889 : span 3 2811 2889 := by
  apply part [
    .inl 3,.inl 17,.inl 13,.inl 3,.inl 43,.inl 5,
    .inl 3,.inr (673,2819,94514,0,0,0),.inr (47,360,10608841,11,41,14),.inl 3,.inl 5,.inr (558,941,342949,0,0,0),
    .inl 3,.inr (130,3955,350983,0,0,0),.inr (157,5292,217429,0,0,0),.inl 3,.inr (101,3752,477721,9,181,0),.inr (967,2501,74934,0,0,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (817,5668,39343,0,0,0),.inl 53,
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 13,.inr (947,6714,28867,0,0,0),
    .inl 3,.inl 11,.inr (79,216,10790137,11,7,13),.inl 3,.inr (28,1423,4630849,11,647,0),.inl 5,
    .inl 3,.inl 41,.inr (45,380,10835701,11,103,0),.inl 3,.inl 5,.inl 13,
    .inl 3,.inr (571,8137,40090,0,0,0),.inl 29,.inl 3,.inr (2521,5716,12967,0,0,0),.inl 7,
    .inl 3,.inl 59,.inl 5,.inl 3,.inl 17,.inl 11,
    .inl 3,.inl 5,.inr (239,504,1567567,10,647,0),.inl 3,.inr (140,5699,237157,0,0,0),.inr (769,4266,57739,0,0,0),
    .inl 3,.inl 7,.inr (532,6373,56043,0,0,0),.inl 3,.inl 11,.inl 5,
    .inl 3,.inl 13,.inl 7,.inl 3,.inl 5,.inl 73,
    .inl 3,.inl 29,.inl 23,.inl 3,.inl 53,.inr (1134,3889,43763,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2889_2967 : span 3 2889 2967 := by
  apply part [
    .inl 3,.inr (98,1121,1760467,10,5,0),.inl 5,.inl 3,.inl 7,.inr (769,2814,89745,0,0,0),
    .inl 3,.inl 5,.inl 11,.inl 3,.inr (725,3847,69992,0,0,0),.inl 7,
    .inl 3,.inr (811,2903,83174,0,0,0),.inl 37,.inl 3,.inr (1453,2092,64621,0,0,0),.inl 5,
    .inl 3,.inl 11,.inr (541,6111,59660,0,0,0),.inl 3,.inl 5,.inr (971,2011,101322,0,0,0),
    .inl 3,.inl 7,.inl 19,.inl 3,.inl 13,.inr (126,139,11366587,11,17,0),
    .inl 3,.inr (883,5842,38671,0,0,0),.inl 5,.inl 3,.inr (2107,6664,14251,0,0,0),.inr (54,325,11413351,11,29,0),
    .inl 3,.inl 5,.inr (337,17568,33937,0,0,0),.inl 3,.inr (980,5521,37211,0,0,0),.inl 11,
    .inl 3,.inr (14,419,34427557,12,5867,0),.inr (2383,4819,17604,0,0,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (2939,7129,9698,0,0,0),.inr (360,4753,118873,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inl 43,.inl 71,.inl 3,.inr (817,5896,42571,0,0,0),.inl 17,
    .inl 3,.inr (227,11102,81619,0,0,0),.inl 5,.inl 3,.inl 19,.inl 23,
    .inl 3,.inl 5,.inl 61,.inl 3,.inl 31,.inr (47,378,11695951,11,7,13),
    .inl 3,.inr (2963,7933,8858,0,0,0),.inl 7,.inl 3,.inl 17,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_2967_3045 : span 3 2967 3045 := by
  apply part [
    .inl 3,.inr (38,2969,1856719,10,7,0),.inl 13,.inl 3,.inl 5,.inl 19,
    .inl 3,.inl 11,.inr (496,5652,75253,0,0,0),.inl 3,.inl 7,.inl 59,
    .inl 3,.inl 67,.inl 5,.inl 3,.inl 47,.inl 7,
    .inl 3,.inl 5,.inl 43,.inl 3,.inr (260,5129,160441,0,0,0),.inl 31,
    .inl 3,.inr (574,18097,20659,0,0,0),.inl 53,.inl 3,.inl 13,.inl 5,
    .inl 3,.inl 7,.inl 17,.inl 3,.inl 5,.inr (234,11627,79669,0,0,0),
    .inl 3,.inr (190,601,1902007,10,23,12),.inl 7,.inl 3,.inl 11,.inl 13,
    .inl 3,.inl 19,.inl 5,.inl 3,.inr (137,308,5193553,11,31,13),.inl 37,
    .inl 3,.inl 5,.inr (1861,6529,18108,0,0,0),.inl 3,.inl 7,.inr (126,1007,1739233,10,5,0),
    .inl 3,.inr (2,3023,36572257,12,23,0),.inl 23,.inl 3,.inr (89,1292,1928677,10,5,0),.inl 5,
    .inl 3,.inl 73,.inl 11,.inl 3,.inl 5,.inr (702,4891,65041,0,0,0),
    .inl 3,.inl 13,.inr (966,12637,18348,0,0,0),.inl 3,.inl 59,.inr (2143,5749,18234,0,0,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (761,1304,227497,0,0,0),.inr (1218,3373,55005,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3045_3124 : span 3 3045 3124 := by
  apply part [
    .inl 3,.inl 5,.inl 7,.inl 3,.inr (620,2135,171559,0,0,0),.inl 17,
    .inl 3,.inl 31,.inl 41,.inl 3,.inr (1708,6733,19864,0,0,0),.inl 5,
    .inl 3,.inl 29,.inr (54,340,12490921,11,29,14),.inl 3,.inl 5,.inl 11,
    .inl 3,.inr (370,613,1016089,9,7,0),.inr (577,7519,53172,0,0,0),.inl 3,.inl 17,.inl 7,
    .inl 3,.inr (1147,8134,24847,0,0,0),.inl 5,.inl 3,.inl 11,.inr (1249,10099,18450,0,0,0),
    .inl 3,.inl 5,.inl 47,.inl 3,.inl 61,.inr (589,18486,21499,0,0,0),
    .inl 3,.inl 7,.inl 31,.inl 3,.inr (4,1543,38112103,12,5,0),.inl 5,
    .inl 3,.inl 37,.inl 7,.inl 3,.inl 5,.inl 23,
    .inl 3,.inl 41,.inl 11,.inl 3,.inr (364,1549,422077,0,0,0),.inr (126,1033,1830181,10,1097,0),
    .inl 3,.inr (443,1778,303019,0,0,0),.inl 5,.inl 3,.inl 7,.inr (135,966,1837273,10,3,11),
    .inl 3,.inl 5,.inr (1554,12324,12547,0,0,0),.inl 3,.inr (2659,6220,14557,0,0,0),.inl 7,
    .inl 3,.inl 13,.inr (3217,4021,18684,0,0,0),.inl 3,.inl 23,.inl 5,
    .inl 3,.inl 17,.inl 79,.inl 3,.inl 5,.inr (54,347,13010419,11,17,0),
    .inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3124_3202 : span 3 3124 3202 := by
  apply part [
    .inl 7,.inl 13,.inl 3,.inr (331,6256,118297,0,0,0),.inl 11,.inl 3,
    .inr (1369,6262,28657,0,0,0),.inl 5,.inl 3,.inr (1567,4453,35308,0,0,0),.inr (285,2838,304897,0,0,0),.inl 3,
    .inl 5,.inr (684,3019,119767,0,0,0),.inl 3,.inl 11,.inl 61,.inl 3,
    .inr (961,1327,194866,0,0,0),.inl 19,.inl 3,.inl 7,.inl 5,.inl 3,
    .inr (1621,6298,24481,0,0,0),.inr (156,1575,1018177,9,47,0),.inl 3,.inl 5,.inl 7,.inl 3,
    .inr (70,631,5690719,11,23,0),.inl 59,.inl 3,.inr (916,1579,174283,0,0,0),.inl 71,.inl 3,
    .inr (2203,2593,44254,0,0,0),.inl 5,.inl 3,.inr (1736,11639,12547,0,0,0),.inl 13,.inl 3,
    .inl 5,.inr (592,8316,51691,0,0,0),.inl 3,.inl 17,.inr (151,9954,169789,0,0,0),.inl 3,
    .inl 11,.inl 7,.inl 3,.inr (631,3367,120688,0,0,0),.inl 5,.inl 3,
    .inr (289,1606,554017,9,61,0),.inr (53,360,13489561,11,233,0),.inl 3,.inl 5,.inr (1061,13734,17713,0,0,0),.inl 3,
    .inl 23,.inr (117,2124,1041577,9,5,0),.inl 3,.inl 7,.inr (1063,1638,149077,0,0,0),.inl 3,
    .inl 13,.inl 5,.inl 3,.inr (4,1597,40825711,12,7,0),.inl 7,.inl 3,
    .inl 5,.inr (41,468,13642669,11,11,0),.inl 3,.inl 37,.inl 19,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3202_3280 : span 3 3202 3280 := by
  apply part [
    .inl 43,.inl 13,.inl 3,.inl 11,.inl 5,.inl 3,
    .inl 7,.inr (1260,2239,93839,0,0,0),.inl 3,.inl 5,.inr (1669,2331,68238,0,0,0),.inl 3,
    .inl 59,.inl 7,.inl 3,.inl 41,.inl 47,.inl 3,
    .inl 17,.inl 5,.inl 3,.inr (1519,5407,32656,0,0,0),.inr (450,3913,152461,0,0,0),.inl 3,
    .inl 5,.inl 11,.inl 3,.inl 7,.inl 23,.inl 3,
    .inl 29,.inr (308,4221,208231,0,0,0),.inl 3,.inr (248,809,1351813,10,5,0),.inl 5,.inl 3,
    .inl 11,.inr (81,240,14003281,11,3697,0),.inl 3,.inl 5,.inl 13,.inl 3,
    .inr (649,16870,24979,0,0,0),.inl 43,.inl 3,.inl 73,.inl 67,.inl 3,
    .inl 7,.inl 5,.inl 3,.inl 23,.inl 17,.inl 3,
    .inl 5,.inl 7,.inl 3,.inr (163,280,6075709,11,13,0),.inl 11,.inl 3,
    .inl 61,.inr (731,14976,25423,0,0,0),.inl 3,.inl 47,.inl 5,.inl 3,
    .inl 13,.inl 31,.inl 3,.inl 5,.inr (1091,15349,16758,0,0,0),.inl 3,
    .inr (50,131,42922153,12,6551,0),.inr (312,17829,50587,0,0,0),.inl 3,.inl 79,.inl 7,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3280_3358 : span 3 3280 3358 := by
  apply part [
    .inr (487,12637,45934,0,0,0),.inl 5,.inl 3,.inr (8,821,43158331,12,6569,0),.inr (1453,9907,19710,0,0,0),.inl 3,
    .inl 5,.inr (496,8631,66457,0,0,0),.inl 3,.inr (1117,4277,59660,0,0,0),.inl 29,.inl 3,
    .inl 7,.inl 11,.inl 3,.inl 19,.inl 5,.inl 3,
    .inr (2,3299,43553401,12,7,0),.inl 7,.inl 3,.inl 5,.inr (702,1741,235981,0,0,0),.inl 3,
    .inl 11,.inl 17,.inl 3,.inl 13,.inr (1103,2394,109819,0,0,0),.inl 3,
    .inl 37,.inl 5,.inl 3,.inl 7,.inl 19,.inl 3,
    .inl 5,.inr (2713,5413,19908,0,0,0),.inl 3,.inl 29,.inl 7,.inl 3,
    .inl 17,.inl 61,.inl 3,.inr (4,1663,44269063,12,5,0),.inl 5,.inl 3,
    .inr (2449,3329,36218,0,0,0),.inr (665,3996,111217,0,0,0),.inl 3,.inl 5,.inl 59,.inl 3,
    .inl 7,.inr (1008,10657,27661,0,0,0),.inl 3,.inl 11,.inr (53,378,14871907,11,5,13),.inl 3,
    .inl 41,.inl 5,.inl 3,.inr (532,17419,32296,0,0,0),.inr (1170,14533,17617,0,0,0),.inl 3,
    .inl 5,.inl 37,.inl 3,.inr (1505,4813,41540,0,0,0),.inr (1117,2719,99162,0,0,0),.inl 3,
    .inl 19,.inr (1093,13729,20124,0,0,0),.inl 3,.inl 7,.inl 5,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3358_3436 : span 3 3358 3436 := by
  apply part [
    .inr (2,3359,45151681,12,11,0),.inl 11,.inl 3,.inl 5,.inl 7,.inl 3,
    .inl 53,.inr (907,1881,178908,0,0,0),.inl 3,.inr (421,11323,64144,0,0,0),.inl 23,.inl 3,
    .inl 11,.inl 5,.inl 3,.inl 17,.inl 43,.inl 3,
    .inl 5,.inl 29,.inl 3,.inr (40,169,45717883,12,6761,0),.inr (713,7693,56394,0,0,0),.inl 3,
    .inl 67,.inl 7,.inl 3,.inl 13,.inl 5,.inl 3,
    .inr (2174,3389,42283,0,0,0),.inr (180,4181,414313,0,0,0),.inl 3,.inl 5,.inl 11,.inl 3,
    .inr (70,97,46124473,12,6791,0),.inr (2707,5683,20376,0,0,0),.inl 3,.inl 7,.inl 13,.inl 3,
    .inr (1567,4142,48509,0,0,0),.inl 5,.inl 3,.inl 11,.inl 7,.inl 3,
    .inl 5,.inl 17,.inl 3,.inl 19,.inr (991,15661,20466,0,0,0),.inl 3,
    .inr (2114,3413,44101,0,0,0),.inr (1753,1764,102989,0,0,0),.inl 3,.inr (61,112,46696723,12,5,0),.inl 5,.inl 3,
    .inl 7,.inr (2058,3499,44460,0,0,0),.inl 3,.inl 5,.inl 41,.inl 3,
    .inl 13,.inl 7,.inl 3,.inr (857,19249,19544,0,0,0),.inl 19,.inl 3,
    .inr (3643,4891,18142,0,0,0),.inl 5,.inl 3,.inr (101,476,6741433,11,29,0),.inr (907,2814,127095,0,0,0),.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3436_3514 : span 3 3436 3514 := by
  apply part [
    .inl 5,.inl 13,.inl 3,.inl 7,.inr (126,1147,2256313,10,5,0),.inl 3,
    .inl 71,.inl 83,.inl 3,.inl 61,.inl 5,.inl 3,
    .inr (1279,3449,74438,0,0,0),.inl 67,.inl 3,.inl 5,.inr (1151,3691,77562,0,0,0),.inl 3,
    .inr (967,7057,48370,0,0,0),.inl 31,.inl 3,.inr (28,247,47851807,12,11,0),.inl 11,.inl 3,
    .inl 7,.inl 5,.inl 3,.inl 13,.inl 29,.inl 3,
    .inl 5,.inl 7,.inl 3,.inl 11,.inl 53,.inl 3,
    .inr (151,4738,468619,0,0,0),.inr (193,3348,519307,0,0,0),.inl 3,.inl 17,.inl 5,.inl 3,
    .inr (98,3053,1126387,10,1019,0),.inr (1305,1489,173584,0,0,0),.inl 3,.inl 5,.inr (1806,4941,37897,0,0,0),.inl 3,
    .inr (739,5059,90610,0,0,0),.inl 19,.inl 3,.inr (832,17749,22999,0,0,0),.inl 7,.inl 3,
    .inr (14,3491,6967039,11,97,0),.inl 5,.inl 3,.inl 29,.inr (90,233,16293691,11,11,0),.inl 3,
    .inl 5,.inr (2677,3551,36036,0,0,0),.inl 3,.inr (200,2135,803623,9,167,0),.inl 47,.inl 3,
    .inl 7,.inl 43,.inl 3,.inr (4,1753,49189183,12,5,0),.inl 5,.inl 3,
    .inr (1073,13729,23474,0,0,0),.inl 7,.inl 3,.inl 5,.inr (1879,8761,21078,0,0,0),.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3514_3592 : span 3 3514 3592 := by
  apply part [
    .inl 79,.inl 13,.inl 3,.inl 31,.inr (966,16677,21649,0,0,0),.inl 3,
    .inr (503,4298,161599,0,0,0),.inl 5,.inl 3,.inl 7,.inl 11,.inl 3,
    .inl 5,.inr (336,12537,83431,0,0,0),.inl 3,.inl 23,.inl 7,.inl 3,
    .inl 37,.inr (739,21204,22543,0,0,0),.inl 3,.inl 11,.inl 5,.inl 3,
    .inr (266,3539,376837,0,0,0),.inl 73,.inl 3,.inl 5,.inl 19,.inl 3,
    .inl 7,.inl 41,.inl 3,.inl 47,.inl 31,.inl 3,
    .inr (1471,7102,34303,0,0,0),.inl 5,.inl 3,.inr (28,1777,7220713,11,223,0),.inl 13,.inl 3,
    .inl 5,.inl 11,.inl 3,.inr (1237,5857,49840,0,0,0),.inl 17,.inl 3,
    .inr (182,509,3907789,10,523,0),.inr (264,12231,112207,0,0,0),.inl 3,.inl 7,.inl 5,.inl 3,
    .inl 11,.inl 37,.inl 3,.inl 5,.inl 7,.inl 3,
    .inr (665,4070,135109,0,0,0),.inl 23,.inl 3,.inl 17,.inr (1193,6229,49374,0,0,0),.inl 3,
    .inl 13,.inl 5,.inl 3,.inl 67,.inl 71,.inl 3,
    .inl 5,.inr (966,5827,65676,0,0,0),.inl 3,.inl 43,.inl 11,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3592_3670 : span 3 3592 3670 := by
  apply part [
    .inr (1999,3593,51686,0,0,0),.inl 7,.inl 3,.inr (1699,1736,126179,0,0,0),.inl 5,.inl 3,
    .inl 23,.inl 19,.inl 3,.inl 5,.inr (126,1201,2473717,10,181,0),.inl 3,
    .inr (793,7210,65581,0,0,0),.inr (601,3492,178813,0,0,0),.inl 3,.inl 7,.inr (401,19543,48006,0,0,0),.inl 3,
    .inl 31,.inl 5,.inl 3,.inr (52,139,52265671,12,7,0),.inl 7,.inl 3,
    .inl 5,.inr (117,2412,1343113,10,19,0),.inl 3,.inl 13,.inr (71,306,17489431,12,29,0),.inl 3,
    .inr (14,3623,7503751,11,1549,0),.inl 11,.inl 3,.inr (37,196,52613263,12,5,0),.inl 5,.inl 3,
    .inl 7,.inl 53,.inl 3,.inl 5,.inl 13,.inl 3,
    .inl 11,.inl 7,.inl 3,.inl 19,.inl 29,.inl 3,
    .inr (997,4093,94666,0,0,0),.inl 5,.inl 3,.inl 37,.inl 23,.inl 3,
    .inl 5,.inr (313,21888,56713,0,0,0),.inl 3,.inl 7,.inl 67,.inl 3,
    .inr (281,494,2810503,10,7,0),.inr (156,1827,1369969,10,5,11),.inl 3,.inl 71,.inl 5,.inl 3,
    .inl 13,.inr (360,1891,576391,0,0,0),.inl 3,.inl 5,.inl 17,.inl 3,
    .inr (490,733,1096957,10,11,11),.inr (1316,7137,41983,0,0,0),.inl 3,.inl 11,.inl 41,.inl 3]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3670_3749 : span 3 3670 3749 := by
  apply part [
    .inl 7,.inl 5,.inl 3,.inr (6967,7348,7753,0,0,0),.inr (1087,16573,22050,0,0,0),.inl 3,
    .inl 5,.inl 7,.inl 3,.inl 17,.inl 37,.inl 3,
    .inl 53,.inr (307,7416,175759,0,0,0),.inl 3,.inl 73,.inl 5,.inl 3,
    .inl 47,.inl 11,.inl 3,.inl 5,.inl 83,.inl 3,
    .inl 19,.inr (1848,8599,25428,0,0,0),.inl 3,.inl 13,.inl 7,.inl 3,
    .inl 11,.inl 5,.inl 3,.inl 31,.inr (78,285,18310111,12,17,0),.inl 3,
    .inl 5,.inr (1176,17613,19699,0,0,0),.inl 3,.inl 41,.inl 13,.inl 3,
    .inl 7,.inl 17,.inl 3,.inr (776,929,569659,0,0,0),.inl 5,.inl 3,
    .inl 43,.inl 7,.inl 3,.inl 5,.inl 11,.inl 3,
    .inr (349,7450,159097,0,0,0),.inl 29,.inl 3,.inr (233,24416,72889,0,0,0),.inr (342,8701,139459,0,0,0),.inl 3,
    .inl 17,.inl 5,.inl 3,.inl 7,.inl 31,.inl 3,
    .inl 5,.inr (89,252,18637669,12,751,0),.inl 3,.inr (187,3160,708517,9,3,10),.inl 7,.inl 3,
    .inr (197,266,8008951,11,53,0),.inr (208,6588,306517,0,0,0),.inl 3,.inl 59,.inl 5,.inl 3,
    .inr (1093,7351,52486,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3749_3827 : span 3 3749 3827 := by
  apply part [
    .inl 13,.inl 3,.inl 5,.inr (162,4309,606049,0,0,0),.inl 3,.inl 7,
    .inl 11,.inl 3,.inr (1879,7852,28789,0,0,0),.inl 73,.inl 3,.inr (3761,4082,27733,0,0,0),
    .inl 5,.inl 3,.inr (2089,3877,52696,0,0,0),.inl 17,.inl 3,.inl 5,
    .inr (1051,5328,76459,0,0,0),.inl 3,.inr (580,6097,121267,0,0,0),.inl 19,.inl 3,.inr (49,154,56964757,12,7547,0),
    .inr (221,1332,1461409,10,59,0),.inl 3,.inl 7,.inl 5,.inl 3,.inr (542,3779,210871,0,0,0),
    .inr (360,2709,443227,0,0,0),.inl 3,.inl 5,.inl 7,.inl 3,.inl 67,
    .inr (631,684,1006279,9,3,11),.inl 3,.inr (947,2371,193736,0,0,0),.inl 11,.inl 3,.inr (238,16279,112543,0,0,0),
    .inl 5,.inl 3,.inr (271,868,1858081,10,1301,0),.inr (66,345,19210291,12,29,0),.inl 3,.inl 5,
    .inl 71,.inl 3,.inl 11,.inr (126,181,19271071,12,3,12),.inl 3,.inr (3002,3803,38557,0,0,0),
    .inl 7,.inl 3,.inl 23,.inl 5,.inl 3,.inl 19,
    .inr (2340,6679,28321,0,0,0),.inl 3,.inl 5,.inl 29,.inl 3,.inl 13,
    .inl 17,.inl 3,.inl 7,.inr (1273,9954,35179,0,0,0),.inl 3,.inr (4993,7642,11701,0,0,0),
    .inl 5,.inl 3,.inr (361,7648,162091,0,0,0),.inl 7,.inl 3,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3827_3905 : span 3 3827 3905 := by
  apply part [
    .inl 13,.inl 3,.inl 47,.inl 79,.inl 3,.inl 11,
    .inr (1036,5751,75703,0,0,0),.inl 3,.inr (728,10001,62047,0,0,0),.inl 5,.inl 3,.inl 7,
    .inr (192,840,2809783,10,37,0),.inl 3,.inl 5,.inr (2562,7459,23769,0,0,0),.inl 3,.inr (769,2290,258337,0,0,0),
    .inl 7,.inl 3,.inl 43,.inr (1283,14274,24919,0,0,0),.inl 3,.inr (2551,3851,46526,0,0,0),
    .inl 5,.inl 3,.inl 13,.inl 11,.inl 3,.inl 5,
    .inr (643,14724,48541,0,0,0),.inl 3,.inl 7,.inr (234,4851,405799,0,0,0),.inl 3,.inr (1951,3863,61214,0,0,0),
    .inl 59,.inl 3,.inl 11,.inl 5,.inl 3,.inl 71,
    .inr (516,6255,143719,0,0,0),.inl 3,.inl 5,.inl 61,.inl 3,.inl 23,
    .inr (204,798,2862703,10,5,0),.inl 3,.inr (277,364,4629139,11,11,0),.inr (703,23274,28549,0,0,0),.inl 3,.inl 7,
    .inl 5,.inl 3,.inl 17,.inl 19,.inl 3,.inl 5,
    .inl 7,.inl 3,.inl 31,.inl 43,.inl 3,.inl 13,
    .inr (396,2537,470359,0,0,0),.inl 3,.inr (112,487,8676949,11,31,14),.inl 5,.inl 3,.inl 11,
    .inl 29,.inl 3,.inl 5,.inl 37,.inl 3,.inl 73]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3905_3983 : span 3 3905 3983 := by
  apply part [
    .inl 13,.inl 3,.inr (977,9176,53281,0,0,0),.inl 7,.inl 3,.inr (14,3911,8743879,11,31,14),
    .inl 5,.inl 3,.inr (103,988,4715467,11,61,0),.inl 41,.inl 3,.inl 5,
    .inl 17,.inl 3,.inr (4231,7840,14533,0,0,0),.inl 11,.inl 3,.inl 7,
    .inl 47,.inl 3,.inr (199,7852,309937,0,0,0),.inl 5,.inl 3,.inl 29,
    .inl 7,.inl 3,.inl 5,.inr (437,10746,103681,0,0,0),.inl 3,.inl 17,
    .inr (684,12464,57241,0,0,0),.inl 3,.inr (209,5012,466579,0,0,0),.inr (558,9191,95371,0,0,0),.inl 3,.inr (14,563,62149573,12,5,0),
    .inl 5,.inl 3,.inl 7,.inl 13,.inl 3,.inl 5,
    .inl 53,.inl 3,.inr (79,100,62433703,12,7,0),.inl 7,.inl 3,.inr (1813,3953,68978,0,0,0),
    .inl 11,.inl 3,.inl 41,.inl 5,.inl 3,.inr (107,3626,1279969,10,19,12),
    .inl 89,.inl 3,.inl 5,.inr (18,1321,20948419,12,41,0),.inl 3,.inl 7,
    .inr (661,3276,230551,0,0,0),.inl 3,.inr (256,7471,261427,0,0,0),.inl 17,.inl 3,.inl 13,
    .inl 5,.inl 3,.inr (532,1987,475147,0,0,0),.inr (53,450,21075451,12,7,13),.inl 3,.inl 5,
    .inl 73,.inl 3,.inl 19,.inr (126,1327,3019873,10,5,0),.inl 3,.inl 31]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_3983_4061 : span 3 3983 4061 := by
  apply part [
    .inl 13,.inl 3,.inl 7,.inl 5,.inl 3,.inl 79,
    .inl 23,.inl 3,.inl 5,.inl 7,.inl 3,.inl 61,
    .inr (54,444,21298681,12,491,0),.inl 3,.inl 11,.inl 19,.inl 3,.inl 53,
    .inl 5,.inl 3,.inr (6661,8008,9631,0,0,0),.inr (117,2670,1645747,10,3,11),.inl 3,.inl 5,
    .inr (784,19539,33637,0,0,0),.inl 3,.inl 13,.inl 71,.inl 3,.inl 23,
    .inl 7,.inl 3,.inl 29,.inl 5,.inl 3,.inr (4019,5581,23162,0,0,0),
    .inl 11,.inl 3,.inl 5,.inl 13,.inl 3,.inl 83,
    .inr (61,396,21619621,12,41,0),.inl 3,.inl 7,.inr (119,1422,3093121,10,13,12),.inl 3,.inl 11,
    .inl 5,.inl 3,.inr (2017,3484,74761,0,0,0),.inl 7,.inl 3,.inl 5,
    .inl 41,.inl 3,.inr (101,6320,826717,9,7,0),.inl 59,.inl 3,.inr (182,311,9343951,11,29,0),
    .inr (546,18439,52572,0,0,0),.inl 3,.inr (28,289,65504743,12,5,0),.inl 5,.inl 3,.inl 7,
    .inr (607,6804,128725,0,0,0),.inl 3,.inl 5,.inl 11,.inl 3,.inr (811,8269,79570,0,0,0),
    .inl 7,.inl 3,.inr (2029,10444,25237,0,0,0),.inl 23,.inl 3,.inr (499,8122,132247,0,0,0)]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4061_4139 : span 3 4061 4139 := by
  apply part [
    .inl 5,.inl 3,.inl 11,.inl 47,.inl 3,.inl 5,
    .inl 79,.inl 3,.inl 7,.inl 17,.inl 3,.inr (1297,4073,102362,0,0,0),
    .inl 29,.inl 3,.inl 31,.inl 5,.inl 3,.inl 41,
    .inr (72,340,22203361,12,97,0),.inl 3,.inl 5,.inr (1361,17082,23431,0,0,0),.inl 3,.inr (1039,9181,57190,0,0,0),
    .inl 11,.inl 3,.inl 13,.inr (47,522,22301407,12,11,0),.inl 3,.inl 7,
    .inl 5,.inl 3,.inl 19,.inr (63,390,22366891,12,2113,0),.inl 3,.inl 5,
    .inl 7,.inl 3,.inl 59,.inl 13,.inl 3,.inl 29,
    .inr (961,7857,73264,0,0,0),.inl 3,.inl 43,.inl 5,.inl 3,.inr (817,6361,106834,0,0,0),
    .inr (180,8357,369361,0,0,0),.inl 3,.inl 5,.inl 19,.inl 3,.inr (10,823,67757593,13,8231,0),
    .inr (504,20041,55249,0,0,0),.inl 3,.inr (71,116,67856407,13,7,0),.inl 7,.inl 3,.inr (331,25298,66887,0,0,0),
    .inl 5,.inl 3,.inl 73,.inl 37,.inl 3,.inl 5,
    .inl 23,.inl 3,.inl 11,.inr (81,306,22761811,12,3943,0),.inl 3,.inl 7,
    .inr (117,1484,3256411,10,17,0),.inl 3,.inr (1213,8272,56431,0,0,0),.inl 5,.inl 3,.inl 17]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4139_4217 : span 3 4139 4217 := by
  apply part [
    .inl 7,.inl 3,.inl 5,.inr (1381,10926,37717,0,0,0),.inl 3,.inr (829,6271,109630,0,0,0),
    .inr (36,691,22927381,12,67,0),.inl 3,.inr (3416,5443,30719,0,0,0),.inl 43,.inl 3,.inl 19,
    .inl 5,.inl 3,.inl 7,.inr (277,4410,469939,0,0,0),.inl 3,.inl 5,
    .inr (81,308,23060269,12,13,14),.inl 3,.inl 53,.inl 7,.inl 3,.inl 11,
    .inr (859,7848,85709,0,0,0),.inl 3,.inl 13,.inl 5,.inl 3,.inl 31,
    .inl 19,.inl 3,.inl 5,.inl 17,.inl 3,.inl 7,
    .inr (144,1218,3322903,10,5,0),.inl 3,.inl 61,.inl 13,.inl 3,.inr (1747,8362,40039,0,0,0),
    .inl 5,.inl 3,.inr (112,523,10006933,11,151,0),.inl 11,.inl 3,.inl 5,
    .inr (349,6984,241177,0,0,0),.inl 3,.inl 17,.inl 83,.inl 3,.inr (14,599,70350157,13,8387,0),
    .inr (601,11124,88307,0,0,0),.inl 3,.inl 7,.inl 5,.inl 3,.inl 37,
    .inl 31,.inl 3,.inl 5,.inl 7,.inl 3,.inl 13,
    .inl 47,.inl 3,.inl 19,.inr (414,14701,98047,0,0,0),.inl 3,.inr (2114,4211,67129,0,0,0),
    .inl 5,.inl 3,.inr (3319,3397,53116,0,0,0),.inr (281,5490,388471,0,0,0),.inl 3,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4217_4295 : span 3 4217 4295 := by
  apply part [
    .inl 11,.inl 3,.inl 23,.inr (171,2814,1250749,10,17,0),.inl 3,.inr (103,1558,3755803,10,337,0),
    .inl 7,.inl 3,.inl 79,.inl 5,.inl 3,.inl 11,
    .inr (540,20351,55117,0,0,0),.inl 3,.inl 5,.inr (119,1494,3414217,10,137,0),.inl 3,.inl 43,
    .inl 37,.inl 3,.inl 7,.inl 61,.inl 3,.inl 17,
    .inl 5,.inl 3,.inl 13,.inl 7,.inl 3,.inl 5,
    .inl 29,.inl 3,.inr (25,340,72275503,13,11,0),.inl 11,.inl 3,.inl 47,
    .inl 67,.inl 3,.inr (304,6244,325021,0,0,0),.inl 5,.inl 3,.inl 7,
    .inr (2130,11676,24877,0,0,0),.inl 3,.inl 5,.inr (49,522,24239419,12,3,13),.inl 3,.inl 19,
    .inl 7,.inl 3,.inr (143,5432,800977,9,17,0),.inr (1531,15877,25614,0,0,0),.inl 3,.inr (2,4271,72991393,13,5,0),
    .inl 5,.inl 3,.inl 83,.inl 17,.inl 3,.inl 5,
    .inl 43,.inl 3,.inl 7,.inr (1427,6247,70434,0,0,0),.inl 3,.inl 13,
    .inl 11,.inl 3,.inr (1723,2143,170644,0,0,0),.inl 5,.inl 3,.inl 23,
    .inr (260,3069,791851,0,0,0),.inl 3,.inl 5,.inl 31,.inl 3,.inl 11]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4295_4374 : span 3 4295 4374 := by
  apply part [
    .inl 13,.inl 3,.inr (307,2716,762031,0,0,0),.inr (342,1433,1297393,10,23,12),.inl 3,.inl 7,
    .inl 5,.inl 3,.inr (269,416,5701807,11,17,0),.inl 79,.inl 3,.inl 5,
    .inl 7,.inl 3,.inl 37,.inr (479,1674,799621,0,0,0),.inl 3,.inr (38,227,74433757,13,8627,0),
    .inr (2767,8971,25884,0,0,0),.inl 3,.inl 89,.inl 5,.inl 3,.inl 53,
    .inr (320,13689,147289,0,0,0),.inl 3,.inl 5,.inr (666,10087,96241,0,0,0),.inl 3,.inl 41,
    .inl 17,.inl 3,.inl 11,.inl 7,.inl 3,.inr (854,14129,53881,0,0,0),
    .inl 5,.inl 3,.inr (44,197,75160231,13,13,0),.inl 13,.inl 3,.inl 5,
    .inr (241,756,3585667,10,11,0),.inl 3,.inr (35,248,75368443,13,19,0),.inl 19,.inl 3,.inl 7,
    .inr (181,1008,3595591,10,13,12),.inl 3,.inr (53,2132,5813611,11,17,13),.inl 5,.inl 3,.inr (794,4349,190633,0,0,0),
    .inl 7,.inl 3,.inl 5,.inr (18,1451,25273519,12,11,0),.inl 3,.inl 31,
    .inr (1297,7821,65208,0,0,0),.inl 3,.inl 23,.inr (1453,1638,278497,0,0,0),.inl 3,.inl 11,
    .inl 5,.inl 3,.inl 7,.inr (97,1890,3630433,10,17,0),.inl 3,.inl 5,
    .inr (84,312,25447969,12,17,0),.inl 3,.inr (23,380,76413823,13,7,0),.inl 7,.inl 3,.inr (2077,4373,73682,0,0,0),
    .inl 13]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4374_4452 : span 3 4374 4452 := by
  apply part [
    .inl 3,.inr (16,547,76623763,13,5,0),.inl 5,.inl 3,.inl 19,.inr (84,2190,3655423,10,47,0),
    .inl 3,.inl 5,.inl 11,.inl 3,.inl 7,.inl 31,
    .inl 3,.inl 67,.inr (2849,4423,53694,0,0,0),.inl 3,.inr (218,4391,707797,0,0,0),.inl 5,
    .inl 3,.inl 11,.inl 59,.inl 3,.inl 5,.inl 19,
    .inl 3,.inl 13,.inr (163,1134,3690553,10,5,0),.inl 3,.inr (37,238,77572057,13,23,0),.inl 23,
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (1538,4409,101149,0,0,0),.inr (1849,14029,26460,0,0,0),
    .inl 3,.inl 5,.inl 7,.inl 3,.inr (883,4270,182659,0,0,0),.inl 11,
    .inl 3,.inr (4987,8836,15661,0,0,0),.inr (2179,11953,26514,0,0,0),.inl 3,.inl 37,.inl 5,
    .inl 3,.inr (91,1264,6024127,11,37,0),.inl 53,.inl 3,.inl 5,.inl 17,
    .inl 3,.inr (443,9817,159980,0,0,0),.inr (373,26586,70207,0,0,0),.inl 3,.inr (769,8866,102253,0,0,0),.inl 7,
    .inl 3,.inl 19,.inl 5,.inl 3,.inl 13,.inl 83,
    .inl 3,.inl 5,.inr (882,1481,537331,0,0,0),.inl 3,.inl 17,.inr (108,247,26364781,12,3,13),
    .inl 3,.inl 7,.inl 11,.inl 3,.inl 29,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4452_4530 : span 3 4452 4530 := by
  apply part [
    .inl 3,.inl 59,.inl 7,.inl 3,.inl 5,.inl 37,
    .inl 3,.inl 11,.inr (18,1487,26542951,12,5,13),.inl 3,.inl 79,.inr (144,1302,3796951,10,5,12),
    .inl 3,.inr (308,899,2574433,10,5,0),.inl 5,.inl 3,.inl 7,.inr (1327,9387,57380,0,0,0),
    .inl 3,.inl 5,.inl 23,.inl 3,.inr (523,8950,153211,0,0,0),.inl 7,
    .inl 3,.inl 13,.inl 17,.inl 3,.inr (2,4481,80344333,13,5,0),.inl 5,
    .inl 3,.inr (59,1064,11493133,11,3,12),.inr (966,14143,52845,0,0,0),.inl 3,.inl 5,.inl 47,
    .inl 3,.inl 7,.inl 13,.inl 3,.inl 11,.inl 89,
    .inl 3,.inl 17,.inl 5,.inl 3,.inr (409,2002,890011,9,3,11),.inr (1369,5886,90500,0,0,0),
    .inl 3,.inl 5,.inr (3919,5293,35226,0,0,0),.inl 3,.inr (901,19810,40993,0,0,0),.inr (751,4788,203617,0,0,0),
    .inl 3,.inl 71,.inl 29,.inl 3,.inl 7,.inl 5,
    .inl 3,.inr (148,4819,1032049,9,7,0),.inl 11,.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (560,6893,191449,0,0,0),.inr (198,10001,373447,0,0,0),.inl 3,.inl 83,.inr (72,377,27297817,12,149,0),
    .inl 3,.inl 11,.inl 5,.inl 3,.inr (14,647,82074541,13,13,0),.inl 13]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4530_4608 : span 3 4530 4608 := by
  apply part [
    .inl 3,.inl 5,.inr (1511,7237,68166,0,0,0),.inl 3,.inl 47,.inl 43,
    .inl 3,.inl 29,.inl 7,.inl 3,.inl 31,.inl 5,
    .inl 3,.inl 61,.inr (2029,3737,99090,0,0,0),.inl 3,.inl 5,.inl 11,
    .inl 3,.inl 19,.inr (733,6929,148518,0,0,0),.inl 3,.inl 7,.inr (2709,7069,39468,0,0,0),
    .inl 3,.inl 13,.inl 5,.inl 3,.inl 11,.inl 7,
    .inl 3,.inl 5,.inr (234,2223,1461601,10,1109,0),.inl 3,.inl 23,.inr (761,2628,380917,0,0,0),
    .inl 3,.inr (919,12979,63952,0,0,0),.inl 13,.inl 3,.inl 41,.inl 5,
    .inl 3,.inl 7,.inr (105,1830,3988093,10,5,12),.inl 3,.inl 5,.inr (109,252,27953269,12,29,0),
    .inl 3,.inr (229,520,6456391,11,7,0),.inl 7,.inl 3,.inl 89,.inl 53,
    .inl 3,.inr (964,2293,349183,0,0,0),.inl 5,.inl 3,.inl 67,.inr (1423,3969,137020,0,0,0),
    .inl 3,.inl 5,.inr (1531,18486,27397,0,0,0),.inl 3,.inl 7,.inl 29,
    .inl 3,.inl 17,.inr (73,378,28210267,12,2351,0),.inl 3,.inr (107,1634,4458127,11,5,0),.inl 5,
    .inl 3,.inr (56,1151,12116413,11,23,0),.inl 61,.inl 3,.inl 5,.inl 13]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4608_4686 : span 3 4608 4686 := by
  apply part [
    .inl 3,.inr (733,16573,64540,0,0,0),.inl 23,.inl 3,.inr (823,4298,222083,0,0,0),.inl 11,
    .inl 3,.inl 7,.inl 5,.inl 3,.inr (806,5513,177481,0,0,0),.inr (2310,3559,95988,0,0,0),
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 11,.inl 19,
    .inl 3,.inr (277,9256,309391,0,0,0),.inl 47,.inl 3,.inl 59,.inl 5,
    .inl 3,.inl 13,.inl 73,.inl 3,.inl 5,.inr (997,4111,194796,0,0,0),
    .inl 3,.inr (1247,4327,148160,0,0,0),.inr (1273,22567,27846,0,0,0),.inl 3,.inl 37,.inl 7,
    .inl 3,.inr (101,644,12338449,11,599,0),.inl 5,.inl 3,.inl 17,.inl 71,
    .inl 3,.inl 5,.inl 41,.inl 3,.inr (130,931,6669541,11,11,13),.inl 67,
    .inl 3,.inl 7,.inr (1553,7686,67801,0,0,0),.inl 3,.inr (79,118,86927653,13,5,0),.inl 5,
    .inl 3,.inl 19,.inl 7,.inl 3,.inl 5,.inr (559,28008,51991,0,0,0),
    .inl 3,.inr (499,9340,174877,0,0,0),.inr (173,2106,2238487,10,5,0),.inl 3,.inl 13,.inr (1148,25537,27873,0,0,0),
    .inl 3,.inl 47,.inl 5,.inl 3,.inl 7,.inl 11,
    .inl 3,.inl 5,.inl 17,.inl 3,.inr (370,937,2373649,10,157,0),.inl 7]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4686_4764 : span 3 4686 4764 := by
  apply part [
    .inl 3,.inr (1568,22717,23147,0,0,0),.inl 83,.inl 3,.inl 11,.inl 5,
    .inl 3,.inl 41,.inr (313,630,4200013,11,17,0),.inl 3,.inl 5,.inr (228,2349,1549351,10,199,0),
    .inl 3,.inl 7,.inr (1609,2617,197442,0,0,0),.inl 3,.inl 23,.inl 97,
    .inl 3,.inr (373,9412,237571,0,0,0),.inl 5,.inl 3,.inr (1129,11227,65926,0,0,0),.inr (2340,3607,99067,0,0,0),
    .inl 3,.inl 5,.inl 11,.inl 3,.inr (437,2870,668821,0,0,0),.inr (131,1512,4237663,11,5,0),
    .inl 3,.inr (337,3052,817123,0,0,0),.inr (121,234,29701387,12,1483,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inl 11,.inl 13,.inl 3,.inl 5,.inl 7,
    .inl 3,.inr (740,3311,345637,0,0,0),.inr (457,28386,65323,0,0,0),.inl 3,.inr (4733,10723,16718,0,0,0),.inl 17,
    .inl 3,.inr (703,23296,51907,0,0,0),.inl 5,.inl 3,.inr (1873,9478,47977,0,0,0),.inl 19,
    .inl 3,.inl 5,.inl 53,.inl 3,.inr (2263,2797,135070,0,0,0),.inl 11,
    .inl 3,.inr (1627,9496,55441,0,0,0),.inl 7,.inl 3,.inl 13,.inl 5,
    .inl 3,.inl 37,.inr (589,28530,51199,0,0,0),.inl 3,.inl 5,.inl 31,
    .inl 3,.inr (35,272,90658963,13,89,0),.inl 89,.inl 3,.inl 7,.inl 13]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4764_4842 : span 3 4764 4842 := by
  apply part [
    .inl 3,.inr (4,2383,90887623,13,5,0),.inl 5,.inl 3,.inr (251,1634,2116327,10,7,0),.inl 7,
    .inl 3,.inl 5,.inr (43,666,30384919,12,3,13),.inl 3,.inr (650,12797,104743,0,0,0),.inl 41,
    .inl 3,.inl 19,.inl 11,.inl 3,.inl 73,.inl 5,
    .inl 3,.inl 7,.inl 17,.inl 3,.inl 5,.inl 61,
    .inl 3,.inl 11,.inl 7,.inl 3,.inr (266,4793,691129,0,0,0),.inl 43,
    .inl 3,.inl 53,.inl 5,.inl 3,.inl 29,.inr (1050,5413,155712,0,0,0),
    .inl 3,.inl 5,.inl 13,.inl 3,.inl 7,.inr (89,2268,4400923,11,5,0),
    .inl 3,.inl 59,.inr (126,229,30844927,12,101,0),.inl 3,.inr (283,442,7123981,11,7,0),.inl 5,
    .inl 3,.inr (364,2407,1018981,9,5,11),.inr (270,16157,204781,0,0,0),.inl 3,.inl 5,.inl 23,
    .inl 3,.inl 31,.inr (126,1607,4428433,11,5,0),.inl 3,.inl 11,.inr (2412,6841,54444,0,0,0),
    .inl 3,.inl 7,.inl 5,.inl 3,.inl 13,.inr (460,4977,393859,0,0,0),
    .inl 3,.inl 5,.inl 7,.inl 3,.inl 19,.inl 17,
    .inl 3,.inr (2419,4489,83452,0,0,0),.inr (3049,10243,29034,0,0,0),.inl 3,.inl 23,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4842_4920 : span 3 4842 4920 := by
  apply part [
    .inl 3,.inr (56,173,93886411,13,11,0),.inl 11,.inl 3,.inl 5,.inr (2604,7603,46056,0,0,0),
    .inl 3,.inl 89,.inl 31,.inl 3,.inl 17,.inl 7,
    .inl 3,.inl 11,.inl 5,.inl 3,.inr (86,113,94468681,13,9719,0),.inr (1231,12717,58680,0,0,0),
    .inl 3,.inl 5,.inl 71,.inl 3,.inl 37,.inr (468,811,2429257,10,5,0),
    .inl 3,.inl 7,.inr (1302,7669,92511,0,0,0),.inl 3,.inr (2,4871,94935793,13,5,0),.inl 5,
    .inl 3,.inr (4,2437,95052751,13,7,0),.inl 7,.inl 3,.inl 5,.inl 11,
    .inl 3,.inl 43,.inl 13,.inl 3,.inr (266,11051,316957,0,0,0),.inr (444,3234,649273,0,0,0),
    .inl 3,.inl 29,.inl 5,.inl 3,.inl 7,.inr (180,7987,650869,0,0,0),
    .inl 3,.inl 5,.inr (2281,13999,29358,0,0,0),.inl 3,.inr (8803,9790,10891,0,0,0),.inl 7,
    .inl 3,.inl 97,.inl 41,.inl 3,.inr (29,338,96108613,13,5,0),.inl 5,
    .inl 3,.inl 17,.inr (1890,7303,68419,0,0,0),.inl 3,.inl 5,.inr (72,409,32127769,12,17,0),
    .inl 3,.inl 7,.inl 11,.inl 3,.inl 31,.inr (439,29484,73363,0,0,0),
    .inl 3,.inr (2437,9832,39679,0,0,0),.inl 5,.inl 3,.inr (4919,9422,20551,0,0,0),.inl 13]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_3_4920_4999 : span 3 4920 4999 := by
  apply part [
    .inl 3,.inl 5,.inl 43,.inl 3,.inr (787,15563,78050,0,0,0),.inl 59,
    .inl 3,.inr (896,28457,37561,0,0,0),.inr (53,558,32403247,12,17,0),.inl 3,.inl 7,.inl 5,
    .inl 3,.inl 71,.inr (1657,19603,29610,0,0,0),.inl 3,.inl 5,.inl 7,
    .inl 3,.inl 41,.inr (1879,3294,155961,0,0,0),.inl 3,.inr (38,4943,5145403,11,7,0),.inl 11,
    .inl 3,.inl 13,.inl 5,.inl 3,.inl 19,.inr (337,29700,96973,0,0,0),
    .inl 3,.inl 5,.inr (127,1638,4674217,11,1499,0),.inl 3,.inl 11,.inl 23,
    .inl 3,.inl 47,.inl 7,.inl 3,.inr (121,574,14067979,11,23,0),.inl 5,
    .inl 3,.inr (1159,7081,119272,0,0,0),.inr (331,18990,155821,0,0,0),.inl 3,.inl 5,.inl 19,
    .inl 3,.inr (1420,20839,33199,0,0,0),.inl 61,.inl 3,.inl 7,.inr (829,16657,71316,0,0,0),
    .inl 3,.inl 37,.inl 5,.inl 3,.inl 23,.inl 7,
    .inl 3,.inl 5,.inr (342,21593,134077,0,0,0),.inl 3,.inl 13,.inr (108,277,33156901,12,29,0),
    .inl 3,.inl 11,.inl 17,.inl 3,.inl 67,.inl 5,
    .inl 3,.inl 7,.inl 97,.inl 3,.inl 5,.inl 13,
    .inl 3]
  · rfl
  · decide +kernel

private theorem range_3 : span 3 0 4999 :=
  (join (join (join (join (join (join piece_3_0_78 piece_3_78_156) (join piece_3_156_234 piece_3_234_312)) (join (join piece_3_312_390 piece_3_390_468) (join piece_3_468_546 piece_3_546_624))) (join (join (join piece_3_624_702 piece_3_702_780) (join piece_3_780_858 piece_3_858_936)) (join (join piece_3_936_1014 piece_3_1014_1092) (join piece_3_1092_1170 piece_3_1170_1249)))) (join (join (join (join piece_3_1249_1327 piece_3_1327_1405) (join piece_3_1405_1483 piece_3_1483_1561)) (join (join piece_3_1561_1639 piece_3_1639_1717) (join piece_3_1717_1795 piece_3_1795_1874))) (join (join (join piece_3_1874_1952 piece_3_1952_2030) (join piece_3_2030_2108 piece_3_2108_2186)) (join (join piece_3_2186_2264 piece_3_2264_2342) (join piece_3_2342_2420 piece_3_2420_2499))))) (join (join (join (join (join piece_3_2499_2577 piece_3_2577_2655) (join piece_3_2655_2733 piece_3_2733_2811)) (join (join piece_3_2811_2889 piece_3_2889_2967) (join piece_3_2967_3045 piece_3_3045_3124))) (join (join (join piece_3_3124_3202 piece_3_3202_3280) (join piece_3_3280_3358 piece_3_3358_3436)) (join (join piece_3_3436_3514 piece_3_3514_3592) (join piece_3_3592_3670 piece_3_3670_3749)))) (join (join (join (join piece_3_3749_3827 piece_3_3827_3905) (join piece_3_3905_3983 piece_3_3983_4061)) (join (join piece_3_4061_4139 piece_3_4139_4217) (join piece_3_4217_4295 piece_3_4295_4374))) (join (join (join piece_3_4374_4452 piece_3_4452_4530) (join piece_3_4530_4608 piece_3_4608_4686)) (join (join piece_3_4686_4764 piece_3_4764_4842) (join piece_3_4842_4920 piece_3_4920_4999))))))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_5_0_62 : span 5 0 62 := by
  apply part [
    .inr (2,11,11,0,0,0),.inr (4,11,71,2,5,0),.inr (2,3,2801,5,7,0),.inl 3,.inr (5,10,3221,5,37,8),.inr (3,4,30941,7,13,0),
    .inl 3,.inr (4,4,88741,8,17,0),.inr (18,151,911,0,0,0),.inl 3,.inr (2,11,292561,9,23,0),.inl 5,
    .inl 3,.inr (4,7,732541,9,29,0),.inr (25,66,17351,7,11,8),.inl 3,.inl 5,.inr (41,396,4271,0,0,0),
    .inl 3,.inr (8,25,579281,9,7,0),.inr (6,7,3500201,10,43,0),.inl 3,.inr (31,506,14621,0,0,0),.inl 7,
    .inl 3,.inr (131,572,5581,0,0,0),.inl 5,.inl 3,.inr (181,638,6191,0,0,0),.inr (131,300,21491,0,0,0),
    .inl 3,.inl 5,.inr (66,761,26881,0,0,0),.inl 3,.inr (211,2221,3850,0,0,0),.inr (6,12,28792661,12,19,0),
    .inl 3,.inl 7,.inr (6,13,39449441,12,79,0),.inl 3,.inr (2,41,48037081,12,83,0),.inl 5,
    .inl 3,.inr (691,701,11528,0,0,0),.inl 7,.inl 3,.inl 5,.inr (66,496,262321,8,7,0),
    .inl 3,.inr (500,1381,15221,0,0,0),.inr (17,66,10332211,11,17,13),.inl 3,.inr (106,211,627091,9,17,11),.inr (191,3348,24061,0,0,0),
    .inl 3,.inr (251,1232,59581,0,0,0),.inl 5,.inl 3,.inl 7,.inl 11,
    .inl 3,.inl 5]
  · rfl
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_5_62_125 : span 5 62 125 := by
  apply part [
    .inr (7,18,262209281,13,23,0),.inl 3,.inr (61,650,973001,9,29,0),.inl 7,.inl 3,.inr (101,1496,319411,9,263,0),
    .inr (41,138,9170881,11,2087,0),.inl 3,.inl 11,.inl 5,.inl 3,.inr (691,2861,37148,0,0,0),
    .inr (25,30,104670301,13,83,0),.inl 3,.inl 5,.inr (132,403,1793161,10,3,11),.inl 3,.inl 7,
    .inr (1301,1601,55242,0,0,0),.inl 3,.inr (571,11786,19301,0,0,0),.inl 13,.inl 3,.inr (172,9431,95531,0,0,0),
    .inl 5,.inl 3,.inr (22,89,93853931,13,163,0),.inr (45,220,19622651,12,613,0),.inl 3,.inl 5,
    .inl 11,.inl 3,.inr (1871,10450,13001,0,0,0),.inr (12,16,1394714501,15,193,0),.inl 3,.inr (991,2311,129556,0,0,0),
    .inr (71,198,22199431,12,19,0),.inl 3,.inl 7,.inl 5,.inl 3,.inl 11,
    .inr (1050,1361,292661,0,0,0),.inl 3,.inl 5,.inl 7,.inl 3,.inl 13,
    .inr (1517,11946,30431,0,0,0),.inl 3,.inr (2,113,2666986681,15,13,0),.inr (19,132,251101831,13,23,16),.inl 3,.inr (31,232,95483851,13,37,0),
    .inl 5,.inl 3,.inr (14,17,3276517921,15,131,0),.inr (61,1200,11106421,11,199,0),.inl 3,.inl 5,
    .inl 13,.inl 3,.inr (121,1250,6586781,11,5,12)]
  · rfl
  · decide +kernel

private theorem range_5 : span 5 0 125 :=
  (join piece_5_0_62 piece_5_62_125)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_7_0_25 : span 7 0 25 := by
  apply part [
    .inr (1,2,1093,5,3,0),.inr (2,2,19531,7,5,0),.inr (6,29,4733,6,7,0),.inl 3,.inr (10,43,45319,7,11,0),.inr (3,4,5229043,11,5,0),
    .inl 3,.inr (4,4,25646167,12,17,0),.inr (18,701,70841,8,5,9),.inl 3,.inr (22,29,5336717,11,5,0),.inl 5,
    .inl 3,.inr (7,28,88009573,13,59,0),.inr (5,6,917087137,14,31,0),.inl 3,.inl 5,.inr (36,71,37140797,12,13,0),
    .inl 3,.inr (40,43,113229229,13,13,0),.inr (294,5839,158341,0,0,0),.inl 3,.inr (43,46,256128979,13,6779,0),.inl 7,
    .inl 3]
  · rfl
  · decide +kernel

private theorem range_7 : span 7 0 25 :=
  piece_7_0_25

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_9_0_10 : span 9 0 10 := by
  apply part [
    .inr (2,13,757,4,3,0),.inr (31,76,829,0,0,0),.inr (54,703,1063,0,0,0),.inl 3,.inr (19,70,1772893,10,11,0),.inr (61,108,1609669,10,29,0),
    .inl 3,.inr (304,307,1270657,10,5,0),.inr (523,20574,29989,0,0,0),.inl 3]
  · rfl
  · decide +kernel

private theorem range_9 : span 9 0 10 :=
  piece_9_0_10

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_11_0_5 : span 11 0 5 := by
  apply part [
    .inr (2,23,3851,5,3,0),.inr (2,2,12207031,11,5,0),.inr (6,1123,293459,9,89,0),.inl 3,.inr (10,15797,1806113,10,11,0)]
  · rfl
  · decide +kernel

private theorem range_11 : span 11 0 5 :=
  piece_11_0_5

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_13_0_3 : span 13 0 3 := by
  apply part [
    .inr (1,2,797161,9,3,0),.inr (2,2,305175781,14,5,0),.inr (2,3,16148168401,16,7,0)]
  · rfl
  · decide +kernel

private theorem range_13 : span 13 0 3 :=
  piece_13_0_3

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_15_0_2 : span 15 0 2 := by
  apply part [
    .inr (22,143,4561,6,3,0),.inr (1364,1741,12851,0,0,0)]
  · rfl
  · decide +kernel

private theorem range_15 : span 15 0 2 :=
  piece_15_0_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_17_0_2 : span 17 0 2 := by
  apply part [
    .inr (2,1871,34511,7,3,0),.inr (4,409,466344409,14,5,0)]
  · rfl
  · decide +kernel

private theorem range_17 : span 17 0 2 :=
  piece_17_0_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_19_0_1 : span 19 0 1 := by
  apply part [
    .inr (2,1597,363889,9,3,0)]
  · rfl
  · decide +kernel

private theorem range_19 : span 19 0 1 :=
  piece_19_0_1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_21_0_1 : span 21 0 1 := by
  apply part [
    .inr (26,1093,368089,9,3,0)]
  · rfl
  · decide +kernel

private theorem range_21 : span 21 0 1 :=
  piece_21_0_1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_23_0_1 : span 23 0 1 := by
  apply part [
    .inr (2,47,1001523179,14,3,0)]
  · rfl
  · decide +kernel

private theorem range_23 : span 23 0 1 :=
  piece_23_0_1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem piece_25_0_1 : span 25 0 1 := by
  apply part [
    .inr (242,8951,391151,0,0,0)]
  · rfl
  · decide +kernel

private theorem range_25 : span 25 0 1 :=
  piece_25_0_1

theorem finish (r e p d : ℕ) (hr : r.Prime) (ro : Odd r) (he : 3 ≤ e) (eo : Odd e)
    (hp : p.Prime) (lt : d<p) (eq : p*d+1=r^e) (ht : (p+d).Prime)
    (sm : r^e ≤ 1000000000000) : goal (p+d) := by
  have two := hr.two_le
  obtain ⟨i,hi⟩ := ro
  obtain ⟨a,ha⟩ := eo
  have low : 3 ≤ r := by omega
  have eu : e < 26 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    (((Nat.pow_le_pow_left low e).trans sm).trans_lt (by decide : 1000000000000 < 3^26))
  let j := i-1
  have hj : r = 2*j+3 := by dsimp [j]; omega
  rcases (show e=3 ∨ e=5 ∨ e=7 ∨ e=9 ∨ e=11 ∨ e=13 ∨ e=15 ∨ e=17 ∨ e=19 ∨ e=21 ∨ e=23 ∨ e=25 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have u : r < 10001 := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 10001^3))
    exact range_3 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 253 := (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 253^5))
    exact range_5 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 53 := (Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 53^7))
    exact range_7 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 23 := (Nat.pow_lt_pow_iff_left (by decide : 9 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 23^9))
    exact range_9 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 13 := (Nat.pow_lt_pow_iff_left (by decide : 11 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 13^11))
    exact range_11 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 9 := (Nat.pow_lt_pow_iff_left (by decide : 13 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 9^13))
    exact range_13 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 7 := (Nat.pow_lt_pow_iff_left (by decide : 15 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 7^15))
    exact range_15 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 7 := (Nat.pow_lt_pow_iff_left (by decide : 17 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 7^17))
    exact range_17 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 5 := (Nat.pow_lt_pow_iff_left (by decide : 19 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 5^19))
    exact range_19 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 5 := (Nat.pow_lt_pow_iff_left (by decide : 21 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 5^21))
    exact range_21 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 5 := (Nat.pow_lt_pow_iff_left (by decide : 23 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 5^23))
    exact range_23 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht
  · have u : r < 5 := (Nat.pow_lt_pow_iff_left (by decide : 25 ≠ 0)).mp
      (sm.trans_lt (by decide : 1000000000000 < 5^25))
    exact range_25 j (by omega) (by omega) p d (by rwa [← hj]) hp lt (by rwa [← hj]) ht

end PowerKernel

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1.H2 := by
  exact PowerKernel.finish
