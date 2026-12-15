import OMAReductions.R_OeisA227923_conjecture_3_R3

import Mathlib

/-! A bit sieve for the cousin-prime variant of A227923.
Adapted from our LTS Wiki e6e0bd887042978a0475 and A233864 proof. -/
namespace PrimeGrid

def geom (d k : ℕ) : ℕ := ((1 <<< (d*k))-1) / ((1 <<< d)-1)

theorem step (d k : ℕ) (hd : 0 < d) :
    geom d (k+1) = (geom d k <<< d) + 1 := by
  have E (l : ℕ) : geom d l * (2^d-1) = 2^(d*l)-1 := by
    have H : 2^d - 1 ∣ 2^(d*l) - 1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    simp only [geom,Nat.shiftLeft_eq,one_mul]
    exact Nat.div_mul_cancel H
  have pos : 0 < 2^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [E, Nat.shiftLeft_eq,add_mul,one_mul,mul_right_comm, E,Nat.mul_succ,pow_add]
  have h : 0 < 2^(d*k) := by positivity
  rw [Nat.sub_mul,one_mul]
  have ht := Nat.le_mul_of_pos_left (2^d) h
  omega

theorem bit (d k i : ℕ) (hd : 0 < d) :
    (geom d k).testBit i = true ↔ d ∣ i ∧ i < d*k := by
  induction k generalizing i with
  | zero => simp [geom]
  | succ k ih =>
    rw [step _ _ hd,Nat.mul_succ]
    have div : 2 ∣ geom d k <<< d := by
      rw [Nat.shiftLeft_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
      simp;omega
    | succ i =>
      have he : ((geom d k <<< d)+1)/2 = (geom d k <<< d)/2 := by omega
      rw [Nat.testBit_add_one,he,← Nat.testBit_add_one,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ih]
      by_cases h : d ≤ i+1
      · rw [Nat.dvd_sub_iff_left h (dvd_refl _)]
        omega
      have nd := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (lt_of_not_ge h)
      simp [nd];omega

def primes := (List.range 2450).filter fun d => decide (5 ≤ d ∧ d.Coprime 6 ∧ (d ≤ 47 ∨ d.Coprime 614889782588491410))
def first (d j : ℕ) := ((if d%6 = j then 7 else 5)*d-j)/6

def mask (d j : ℕ) := geom d (1000000/d+1) <<< first d j

def strike : List ℕ → ℕ
  | [] => 1
  | d :: ds => mask d 1 ||| mask d 5 ||| strike ds

def full := geom 1 1000001
def candidates := full ^^^ (full &&& strike primes)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem bases : primes.all (fun d => [1,5].all (fun j =>
    let z := 6*first d j + j
    decide (2*d ≤ z ∧ z < 8*d ∧ d ∣ z))) = true := by decide +kernel
theorem mask_covers (d j y : ℕ) (hd : d ∈ primes) (hj : j ∈ ([1,5] : List ℕ))
    (hy : y ≤ 1000000) (lo : 2*d ≤ 6*y+j) (dvd : d ∣ 6*y+j) :
    (mask d j).testBit y = true := by
  obtain ⟨le,co,_⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
  have B := List.all_eq_true.mp (List.all_eq_true.mp bases d hd) j hj
  let r := first d j
  have hz : 2*d ≤ 6*r+j ∧ 6*r+j < 8*d ∧ d ∣ 6*r+j := of_decide_eq_true B
  have hle : r ≤ y := by
    by_contra! h
    have dv : d ∣ 6*(r-y) := by
      rw [show 6*(r-y) = (6*r+j)-(6*y+j) by omega]
      exact Nat.dvd_sub hz.2.2 dvd
    have := Nat.le_of_dvd (by omega : 0 < r-y) (co.dvd_of_dvd_mul_left dv)
    omega
  have dv : d ∣ 6*(y-r) := by
    rw [show 6*(y-r) = (6*y+j)-(6*r+j) by omega]
    exact Nat.dvd_sub dvd hz.2.2
  have hb : 1000000 < (1000000/d+1)*d := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  rw [mul_comm _ d] at hb
  rw [mask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by omega)]
  exact ⟨hle,co.dvd_of_dvd_mul_left dv,by change y-r < _;omega⟩

theorem struck (ds : List ℕ) (d y j : ℕ) (hd : d ∈ ds) (hj : j ∈ ([1,5] : List ℕ))
    (hh : (mask d j).testBit y = true) : (strike ds).testBit y = true := by
  induction ds with
  | nil => simp at hd
  | cons p ps ih =>
    rw [strike,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hd with rfl|hs
    · simp at hj
      rcases hj with rfl|rfl <;> simp [hh]
    exact Or.inr (ih hs)
def offsets : List ℕ := [
  1,2,4,5,7,9,14,15,19,22,29,30,32,39,40,42,47,49,
  60,70,72,74,82,85,99,107,109,110,114,120,124,127,135,152,159,169,
  170,172,175,184,204,205,215,235,240,242,247,250,252,260,264,267,289,302,
  315,317,322,329,334,340,344,345,355,357,379,390,392,399,400,410,424,425,
  449,450,457,459,470,484,490,494,495,504,550,555,560,565,569,575,582,590,
  599,604,627,630,634,637,642,644,652,670,679,702,712,725,729,732,735,747,
  789,799,812,820,824,834,840,842,847,862,872,880,884,889,900,907,917,940,
  952,957,975,984,1009,1017,1019,1022,1029,1044,1045,1054,1055,1075,1082,1087,1092,1094,
  1097,1127,1150,1164,1174,1180,1184,1187,1192,1199,1202,1225,1239,1257,1274,1275,1282,1304,
  1307,1314,1317,1345,1349,1352,1374,1379,1419,1444,1449,1457,1492,1495,1505,1510,1537,1549,
  1562,1570,1579,1580,1590,1605,1615,1632,1677,1682,1694,1709,1712,1719,1722,1755,1765,1769,
  1782,1785,1789,1797,1800,1814,1862,1887,1895,1899,1912,1920,1925,1930,1950,1964,1967,1969,
  1972,1985,1990,2002,2007,2017,2020,2034,2044,2055,2109,2112,2132,2137,2150,2154,2160,2167,
  2175,2205,2219,2242,2244,2259,2270,2275,2294,2314,2317,2319,2335,2347,2359,2360,2375,2387,
  2415,2427,2437,2445,2450,2457,2464,2472,2480,2490,2517,2527,2529,2539,2545,2567,2595,2632,
  2634,2667,2682,2717,2737,2749,2759,2779,2802,2814,2822,2860,2882,2892,2930,2945,2947,2990,
  2997,3007,3022,3032,3039,3057,3074,3077,3122,3129,3194,3217,3232,3239,3277,3292,3315,3319,
  3320,3332,3344,3375,3402,3407,3449,3459,3462,3465,3487,3502,3537,3557,3602,3617,3634,3712,
  3747,3757,3792,3887,3927,3997,4047,4092,4102,4162,4267,4307,4352,4417,4482,4547,4592,4597,
  4667,4762,4792,4817,4827,4837,4867,4922,5112,5142,5287,5357,5397,5427,5462,5532,5657,5972,
  6042,6127,6332,6417,6592,6662,6897,7012,7102,7352,7607,8122,9287,11132]


def cover : List ℕ → ℕ
  | [] => 0
  | x :: xs => (candidates <<< x) ||| cover xs

def targets := geom 1 999999 <<< 2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 16384 in
theorem checked : (cover offsets &&& targets) = targets := by decide +kernel
theorem select (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 2449) : p ∈ primes := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
  have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have H := Nat.le_of_dvd (by decide : 0 < 6) h
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from h) with h2|h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega)
  refine ⟨lo,cop,?_⟩
  by_cases small : p ≤ 47
  · exact Or.inl small
  right
  rw [hp.coprime_iff_not_dvd,show 614889782588491410 = primorial 47 by decide +kernel,
    hp.dvd_primorial_iff]
  exact small

theorem cousin (y j : ℕ) (hy : y ≤ 999999) (hj : j ∈ ([1,5] : List ℕ)) (pos : 0 < y)
    (flag : candidates.testBit y = true) : (6*y+j).Prime := by
  have H := (bit 1 1000001 y (by decide)).mpr ⟨one_dvd _,by omega⟩
  simp only [candidates,full,Nat.testBit_xor,Nat.testBit_and,H,Bool.true_and,
    Bool.true_xor,Bool.not_eq_true'] at flag
  by_contra np
  let d := (6*y+j).minFac
  have aux : j = 1 ∨ j = 5 := by simpa using hj
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have dvd : d ∣ 6*y+j := Nat.minFac_dvd _
  have small := hp.two_le
  have low : 5 ≤ d := by
    by_contra! h
    have cases : d=2 ∨ d=3 ∨ d=4 := by omega
    rcases cases with h|h|h <;> rw [h] at dvd hp <;> omega
  have sq : d^2 ≤ 6*y+j := Nat.minFac_sq_le_self (by omega) np
  have hi : d ≤ 2449 := by
    by_contra! g
    have := Nat.pow_le_pow_left (show 2450 ≤ d by omega) 2
    omega
  have hd := select d hp low hi
  have bad := struck _ _ _ _ hd hj (mask_covers d j y hd hj (by omega) (by nlinarith) dvd)
  simp [bad] at flag

def fast (z : ℕ) := if z ≤ 365 then decide z.Prime else decide (z.Coprime 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990)
theorem fast_prime (z : ℕ) (hz : z ≤ 133583) (h : fast z = true) : z.Prime := by
  unfold fast at h
  split at h
  · exact of_decide_eq_true h
  rename_i big
  have table : ∀ i : Fin 366, 2 ≤ i.val → ¬ i.val.Coprime 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990 := by decide +kernel
  by_contra np
  have hp := Nat.minFac_prime (by omega : z ≠ 1)
  have sq := Nat.minFac_sq_le_self (by omega) np
  have le : z.minFac < 366 := by
    by_contra! H
    have := Nat.pow_le_pow_left H 2
    omega
  have co := of_decide_eq_true h
  exact table ⟨_,le⟩ hp.two_le (co.coprime_dvd_left (Nat.minFac_dvd z))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem valid : offsets.all (fun x => decide (0 < x) && decide (x ≤ 11132) &&
    fast (6*x-1) && fast (12*x-1)) = true := by decide +kernel
theorem recover (xs : List ℕ) (n : ℕ) (h : (cover xs).testBit n = true) :
    ∃ x ∈ xs, x ≤ n ∧ candidates.testBit (n-x) = true := by
  induction xs with
  | nil => simp [cover] at h
  | cons x xs ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨le,t⟩|h
    · exact ⟨_,List.mem_cons_self,le,t⟩
    obtain ⟨d,mem,e⟩ := ih h
    exact ⟨d,List.mem_cons_of_mem _ mem,e⟩

theorem nozero : candidates.testBit 0 = false := by
  have H (ds : List ℕ) : (strike ds).testBit 0 = true := by
    induction ds with
    | nil => decide
    | cons d ds ih => rw [strike,Nat.testBit_or,ih,Bool.or_true]
  rw [candidates,Nat.testBit_xor,Nat.testBit_and,H]
  cases full.testBit 0 <;> rfl

theorem prefixRange : ∀ n : ℕ, 1 < n → n ≤ 1000000 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ x ≤ 11132 ∧
      (6*x-1).Prime ∧ (12*x-1).Prime ∧ (6*y+1).Prime ∧ (6*y+5).Prime := by
  intro n hn hu
  have T : targets.testBit n = true := by
    rw [targets,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by decide)]
    exact ⟨by omega,one_dvd _,by omega⟩
  have H := congrArg (fun z : ℕ => z.testBit n) checked
  simp only [Nat.testBit_and,T,Bool.and_true] at H
  obtain ⟨x,mem,le,C⟩ := recover offsets n H
  have V := List.all_eq_true.mp valid x mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at V
  have xlo := V.1.1.1
  have xhi := V.1.1.2
  have ylo : 0 < n-x := by
    by_contra! h
    rw [show n-x=0 by omega,nozero] at C
    contradiction
  exact ⟨x,n-x,xlo,ylo,by omega,xhi,fast_prime _ (by omega) V.1.2,
    fast_prime _ (by omega) V.2,cousin _ 1 (by omega) (by simp) ylo C,
    cousin _ 5 (by omega) (by simp) ylo C⟩
end PrimeGrid

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R3.H1 := PrimeGrid.prefixRange
