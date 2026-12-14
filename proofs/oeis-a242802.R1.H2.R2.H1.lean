import OMAReductions.R_oeis_a242802_R1_H2_R2
import Mathlib

/-! Kernel bitset verification of A242802 for 3001 through one million. -/

namespace SunShift

open OMA.S_oeis_a242802

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a372975.R1.H2.R1.lean#L32-L54 (via LTS Wiki)
lemma geometric_bit {p k j : ℕ} (hp : 0 < p) (hj : j < k) :
    ((2^(p*k)-1)/(2^p-1)).testBit (p*j) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hbase : 1 < 2^p := lt_of_le_of_lt hp (Nat.lt_pow_self (by decide : 1 < 2))
    have hlo : 0 < 2^(p*k) := Nat.pow_pos (by decide)
    have hden : 0 < 2^p-1 := by omega
    have e : 2^(p*(k+1))-1 = (2^p-1)*2^(p*k)+(2^(p*k)-1) := by
      rw [Nat.mul_add,Nat.mul_one,pow_add]
      have eq := Nat.mul_sub_right_distrib (2^p) 1 (2^(p*k))
      have hh := Nat.mul_le_mul_right (2^(p*k)) hbase.le
      rw [Nat.one_mul] at eq hh
      rw [eq]
      rw [Nat.mul_comm (2^(p*k)) (2^p)]
      omega
    rw [e,Nat.mul_add_div hden]
    rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|lt
    · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by
        have := Nat.div_le_self (2^(p*j)-1) (2^p-1); omega)]
      rfl
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left lt hp)]
      exact ih lt


def D : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]
def dict : List (ℕ × ℕ × ℕ) :=
  [(2,3,2),
   (3,5,2),
   (4,7,2),
   (7,17,5),
   (11,31,17),
   (13,41,19),
   (17,59,7),
   (18,61,17),
   (21,73,7),
   (31,127,41),
   (37,157,17),
   (46,199,13),
   (48,223,79),
   (49,227,139),
   (52,239,23),
   (53,241,191),
   (58,271,257),
   (60,281,89),
   (64,311,277),
   (66,317,293),
   (70,349,5),
   (71,353,179),
   (72,359,5),
   (73,367,181),
   (75,379,283),
   (81,419,269),
   (85,439,31),
   (93,487,199),
   (96,503,131),
   (100,541,211),
   (102,557,71),
   (109,599,11),
   (117,643,11),
   (119,653,439),
   (127,709,67),
   (143,823,541),
   (149,859,761),
   (160,941,347),
   (162,953,853),
   (189,1129,227),
   (194,1181,347),
   (200,1223,691),
   (206,1277,31),
   (215,1319,773),
   (232,1459,283),
   (243,1543,127),
   (246,1559,1033),
   (247,1567,977),
   (250,1583,19),
   (252,1601,1493),
   (278,1789,547),
   (282,1831,461),
   (283,1847,1723),
   (286,1871,857),
   (327,2179,733),
   (328,2203,1753),
   (330,2213,2099),
   (355,2389,1319),
   (368,2503,823),
   (386,2663,683),
   (391,2689,2297),
   (439,3067,2557),
   (440,3079,7),
   (442,3089,1237),
   (453,3203,1301),
   (457,3229,1399),
   (461,3259,509),
   (467,3319,199),
   (477,3389,881),
   (479,3407,1451),
   (485,3463,2699),
   (510,3643,3593),
   (527,3793,547),
   (528,3797,827),
   (539,3889,3319),
   (542,3917,1019),
   (588,4283,1231),
   (590,4297,3911),
   (597,4373,293),
   (605,4451,103),
   (616,4547,1277),
   (627,4643,2029),
   (644,4789,409),
   (645,4793,431),
   (655,4903,1033),
   (686,5147,1283),
   (705,5323,2099),
   (706,5333,491),
   (710,5387,4909),
   (714,5413,3313),
   (718,5437,4339),
   (719,5441,1907),
   (724,5479,1733),
   (734,5563,5419),
   (755,5741,4973),
   (774,5879,2423),
   (786,6029,2677),
   (800,6133,23),
   (811,6229,2381),
   (823,6323,3319),
   (848,6563,1277),
   (861,6679,3739),
   (867,6719,31),
   (870,6761,4111),
   (880,6833,6701),
   (896,6971,1097),
   (899,6991,1913),
   (958,7549,197),
   (975,7687,2381),
   (981,7727,5939),
   (992,7853,1987),
   (993,7867,2963)]
def stripe (d : ℕ) : ℕ :=
  ((1 <<< (d*(1000000/d+1)))-1)/(2^d-1)
def strike : List ℕ → ℕ
  | [] => 0
  | d :: ds => stripe d ||| strike ds
def mask := ((1 <<< 1000001)-1) ^^^ strike D
def cover (m : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => (m <<< x.1) ||| cover m xs
def want : ℕ := ((1 <<< 1000001)-1) ^^^ ((1 <<< 3001)-1)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem covered : cover mask dict &&& want = want := by decide +kernel


def small (n : ℕ) : Bool :=
  if n ≤ 90 then decide n.Prime else decide (n.gcd (Nat.factorial 90) = 1)

def scan (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scan a n + if small (a+n) then 1 else 0

def ok (a b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k,r,q) :: xs =>
    decide (a ≤ r) && decide (r ≤ 8100) && decide (1 ≤ k) && decide (k ≤ 1000) &&
    decide (q < r) && small q && small r && decide (k*q % r = 1) &&
    decide (b + scan a (r-a) = k-1) && ok r (k-1) xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem rows_ok : ok 0 0 dict = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem D_ok : ∀ i : Fin 1001, small i.val = true → i.val ∈ D := by decide +kernel

theorem small_spec (n : ℕ) (h : n ≤ 8100) : small n = true ↔ n.Prime := by
  unfold small
  split_ifs with h90
  · simp
  rw [decide_eq_true_eq]
  constructor
  · intro hg
    by_contra hn
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hn
    have hle : n.minFac ≤ 90 := by
      by_contra! h'
      nlinarith
    apply hq.not_dvd_one
    rw [← hg]
    exact Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hq.pos hle)
  exact fun hp => (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

theorem scan_spec (a b : ℕ) (h : a+b ≤ 8100) :
    Nat.count Nat.Prime (a+b) = Nat.count Nat.Prime a + scan a b := by
  induction b with
  | zero => simp [scan]
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), scan, Nat.add_assoc]
    simp only [small_spec (a+b) (by omega)]

theorem valid (xs : List (ℕ × ℕ × ℕ)) (a b : ℕ)
    (hc : Nat.count Nat.Prime a = b) (h : ok a b xs = true) :
    ∀ x ∈ xs, x.1 ≤ 1000 ∧ InA242754 x.1 := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,r,q⟩ := x
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hr⟩,hk⟩,hu⟩,hq⟩,pq⟩,pr⟩,hm⟩,hs⟩,ht⟩ := h
    have cr : Nat.count Nat.Prime r = k-1 := by
      have hh := scan_spec a (r-a) (by omega)
      rw [Nat.add_sub_of_le ha,hc,hs] at hh
      exact hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have hpk : nthPrime k = r := by
        unfold nthPrime
        rw [← cr]
        exact Nat.nth_count ((small_spec r hr).mp pr)
      refine ⟨hu,hk,q,(small_spec q (by omega)).mp pq,?_,?_⟩
      · simpa only [hpk] using hq
      · simpa only [hpk] using hm
    exact ih _ _ cr ht x hx

theorem hit {n d : ℕ} (h : d ∈ D) (hd : 0 < d) (hn : n ≤ 1000000) (hdiv : d ∣ n) :
    (strike D).testBit n = true := by
  have hs : (stripe d).testBit n = true := by
    have hle : n / d < 1000000 / d + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hn)
    have hw := geometric_bit hd hle
    rw [Nat.mul_div_cancel' hdiv] at hw
    simpa only [stripe,Nat.shiftLeft_eq,one_mul] using hw
  suffices ∀ L : List ℕ, d ∈ L → (strike L).testBit n = true from this _ h
  intro L hl
  induction L with
  | nil => simp at hl
  | cons a t ih =>
    rw [strike,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hl with rfl|hl
    · exact Or.inl hs
    exact Or.inr (ih hl)

theorem prime_bit {n : ℕ} (hn : 1000 < n) (hu : n ≤ 1000000)
    (h : mask.testBit n = true) : n.Prime := by
  by_contra hn'
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have he := Nat.minFac_sq_le_self (show 0 < n by omega) hn'
  have hd : n.minFac ≤ 1000 := by
    by_contra! h'
    nlinarith
  have hm := D_ok ⟨n.minFac,by omega⟩ ((small_spec _ (by omega : n.minFac ≤ 8100)).mpr hp)
  have hs := hit hm hp.pos hu (Nat.minFac_dvd n)
  have hb (j : ℕ) : ((1 <<< j : ℕ)-1).testBit n = decide (n < j) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  rw [mask,Nat.testBit_xor,hb,hs,decide_eq_true (by omega)] at h
  contradiction

theorem cover_bit {m n : ℕ} {xs : List (ℕ × ℕ × ℕ)}
    (h : (cover m xs).testBit n = true) :
    ∃ x ∈ xs, m.testBit (n-x.1) = true := by
  induction xs with
  | nil => simp [cover] at h
  | cons x xs ih =>
    rw [cover, Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    rcases h with ⟨_,h⟩|h
    · exact ⟨x,by simp,h⟩
    obtain ⟨y,hy,h⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem _ hy,h⟩

theorem first_million (n : ℕ) (hn : 3000 < n) (hu : n ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ n-p ≤ 1000 ∧ InA242754 (n - p) := by
  have hw : want.testBit n = true := by
    have hb (j : ℕ) : ((1 <<< j : ℕ)-1).testBit n = decide (n < j) := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    rw [want,Nat.testBit_xor,hb,hb,decide_eq_true (by omega),decide_eq_false (by omega)]
    rfl
  have hc := congrArg (fun m : ℕ => m.testBit n) covered
  change (cover mask dict &&& want).testBit n = want.testBit n at hc
  rw [Nat.testBit_and,hw,Bool.and_true] at hc
  obtain ⟨x,hx,hb⟩ := cover_bit hc
  obtain ⟨hk,ha⟩ := valid dict 0 0 (by simp) rows_ok x hx
  have ht := ha.1
  refine ⟨n-x.1,prime_bit (by omega) (by omega) hb,by omega,by omega,?_⟩
  rwa [show n-(n-x.1) = x.1 by omega]

theorem unbounded_shifts (K n : ℕ) (hn : 2*K < n) (hf : K.factorial ∣ n)
    (p : ℕ) (hp : p.Prime) (hlt : p < n) (ha : InA242754 (n-p)) :
    K < n-p := by
  by_contra! h
  have hd : n-p ∣ n := (Nat.dvd_factorial (by omega) h).trans hf
  have he : n-p ∣ p := by
    have := (Nat.dvd_sub_iff_right (by omega : n-p ≤ n) hd).mpr (dvd_refl _)
    rwa [show n-(n-p) = p by omega] at this
  have hk : n-p = 1 := (Nat.dvd_prime hp).mp he |>.resolve_right (by omega)
  rw [hk] at ha
  obtain ⟨_,q,hq,hq',_⟩ := ha
  have h2 : nthPrime 1 = 2 := by
    unfold nthPrime
    have h := Nat.nth_count Nat.prime_two
    rw [show Nat.count Nat.Prime 2 = 0 by decide] at h
    exact h
  rw [h2] at hq'
  exact hq'.not_ge hq.two_le

end SunShift

theorem OMA.solution : OMA.R_oeis_a242802_R1_H2_R2.H1 := SunShift.first_million
