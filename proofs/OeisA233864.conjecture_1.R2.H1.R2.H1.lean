import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R2

import Mathlib

/-! Simultaneous symmetric prime windows with prime predecessor distance.
At bit c we test primality at c-d and c+d using opposite translations. -/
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

def multiples (d : ℕ) := geom (1*d) (1048575/d+1) <<< (2*d)
def strike : ℕ → ℕ
  | 0 => geom 1 2
  | k+1 => if (strike k).testBit (k+2) then strike k else strike k ||| multiples (k+2)

def grid := geom 1 1048576 ^^^ (geom 1 1048576 &&& strike 1023)

theorem multiple (d i : ℕ) (hd : 0 < d) (hi : i ≤ 1048575) :
    (multiples d).testBit (1*i) = true ↔ d ∣ i ∧ 2*d ≤ i := by
  rw [multiples,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by omega)]
  have hb : 1048575 < (1048575/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  rw [mul_comm _ d] at hb
  rw [mul_assoc]
  by_cases le : 2*d ≤ i
  · have eq : 1*i-2*d = 1*(i-2*d) := by omega
    rw [eq, Nat.mul_dvd_mul_iff_left (by decide : 0 < 1),
        Nat.dvd_sub_iff_left le (dvd_mul_left d 2)]
    omega
  omega

theorem struck (k i : ℕ) (hk : k ≤ 1023) (hi : i ≤ 1048575) :
    (strike k).testBit (1*i) = true ↔
      i < 2 ∨ ∃ d : ℕ, d.Prime ∧ d ≤ k+1 ∧ d ∣ i ∧ 2*d ≤ i := by
  induction k generalizing i with
  | zero =>
    rw [strike, bit _ _ _ (by decide)]
    simp only [dvd_mul_right,true_and]
    have no : ¬∃ d : ℕ, d.Prime ∧ d ≤ 0+1 ∧ d ∣ i ∧ 2*d ≤ i := by
      rintro ⟨d,a,b,_⟩; have := a.two_le; omega
    rw [or_iff_left no];omega
  | succ k ih =>
    have B : (strike k).testBit (k+2) = true ↔ ¬ (k+2).Prime := by
      by_cases small : k+2 ≤ 1048575
      · have E := ih _ (by omega) small
        rw [one_mul] at E
        rw [E]
        constructor
        · rintro (h|⟨d,a,_,c,e⟩) p
          · omega
          have := a.two_le
          have := (Nat.dvd_prime p).mp c
          omega
        intro np
        have h := Nat.minFac_prime (by omega : k+2 ≠ 1)
        have u := h.two_le
        have sq := Nat.minFac_sq_le_self (by omega) np
        exact .inr ⟨_,h,by nlinarith,Nat.minFac_dvd _,by nlinarith⟩
      omega
    by_cases prime : (k+2).Prime
    swap
    · rw [strike,if_pos (B.mpr prime),ih _ (by omega) hi]
      constructor
      · rintro (h|⟨d,a,b,c,e⟩)
        · exact .inl h
        exact .inr ⟨d,a,by omega,c,e⟩
      rintro (h|⟨d,a,b,c,e⟩)
      · exact .inl h
      have ne : d ≠ k+2 := by intro h; rw [h] at a; contradiction
      exact .inr ⟨d,a,by omega,c,e⟩
    rw [strike,if_neg (mt B.mp (not_not.mpr prime)),Nat.testBit_or,Bool.or_eq_true,ih _ (by omega) hi,multiple _ _ (by omega) hi]
    constructor
    · rintro ((h|⟨d,a,b,c,e⟩)|⟨c,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d,a,by omega,c,e⟩
      exact Or.inr ⟨k+2,prime,le_rfl,c,e⟩
    rintro (h|⟨d,a,b,c,e⟩)
    · exact Or.inl (Or.inl h)
    by_cases h : d=k+2
    · subst d; exact Or.inr ⟨c,e⟩
    exact Or.inl (Or.inr ⟨d,a,by omega,c,e⟩)

theorem hitAux (m : ℕ) (hm : 1023 = m) (i : ℕ) (hi : i ≤ 1048575) : (geom 1 1048576 ^^^ (geom 1 1048576 &&& strike m)).testBit (1*i) = true ↔ i.Prime := by
  have H := (bit 1 1048576 (1*i) (by decide)).mpr ⟨dvd_mul_right _ _,by omega⟩
  rw [Nat.testBit_xor,Nat.testBit_and,H]
  simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, struck m i (by omega) hi]
  constructor
  · intro hn
    have hi2 : 2 ≤ i := by by_contra! h; exact hn (.inl h)
    by_contra h
    let d := i.minFac
    have D : 2 ≤ d := (Nat.minFac_prime (by omega : i≠1)).two_le
    have sq : d^2 ≤ i := Nat.minFac_sq_le_self (by omega) h
    have le : d ≤ m+1 := by
      by_contra! H
      have := Nat.pow_le_pow_left (show 1025 ≤ d by omega) 2
      omega
    exact hn (.inr ⟨d,Nat.minFac_prime (by omega),le,Nat.minFac_dvd i,by nlinarith⟩)
  · intro hp
    rintro (h|⟨d,a,_,c,e⟩)
    · exact (not_lt_of_ge hp.two_le) h
    have := a.two_le
    have := (Nat.dvd_prime hp).mp c
    omega

set_option maxRecDepth 8192 in
theorem hit (i : ℕ) (hi : i ≤ 1048575) : grid.testBit i = true ↔ i.Prime := by
  have H := hitAux 1023 rfl i hi
  rw [one_mul i] at H
  unfold grid
  exact H

def offsets : List ℕ :=
  [4,6,8,12,14,18,20,24,30,32,38,42,44,48,54,60,62,68,72,
    74,80,84,90,98,102,104,108,110,114,128,132,138,140,150,152,158,164,168,
    174,180,182,192,194,198,200,212,224,228,230,234,240,242,252,258,264,270,272,
    278,282,284,294,308,312,314,318,332,338,348,350,354,360,368,374,380,384,390,
    398,402,410,420,422,432,434,440,444,450,458,462,464,468,480,488,492,500,504,
    510,522,524,542,548,558,564,570,572,578,588,594,600,602,608,614,618,620,632,
    642,644,648,654,660,662,674,678,684,692,702,710,720,728,734,740,744,752,758,
    762,770,774,788,798,810,812,822,824,828,830,840,854,858,860,864,878,882,884,
    888,908,912,920,930,938,942,948,954,968,972,978,984,992,998,1010,1014,1020,1022,
    1032,1034,1040,1050,1052,1062,1064,1070,1088,1092,1094,1098,1104,1110,1118,1124,1130,1152,1154,
    1164,1172,1182,1188,1194,1202,1214,1218,1224,1230,1232,1238,1250,1260,1278,1280,1284,1290,1292,
    1298,1302,1304,1308,1320,1322,1328,1362,1368,1374,1382,1400,1410,1424,1428,1430,1434,1440,1448,
    1452,1454,1460,1472,1482,1484,1488,1490,1494,1500,1512,1524,1532,1544,1550,1554,1560,1568,1572,
    1580,1584,1598,1602,1608,1610,1614,1620,1622,1638,1658,1664,1668,1670,1694,1698,1700,1710,1722,
    1724,1734,1742,1748,1754,1760,1784,1790,1812,1824,1832,1848,1862,1868,1872,1874,1878,1880,1890,
    1902,1914,1932,1934,1950,1952,1974,1980,1994,1998,2000,2004,2012,2018,2030,2040,2054,2064,2070,
    2082,2084,2088,2090,2100,2112,2114,2130,2144,2154,2162,2180,2204,2214,2240,2244,2270,2274,2282,
    2294,2310,2334,2340,2352,2382,2384,2390,2394,2400,2424,2438,2460,2474,2504,2540,2544,2550,2580,
    2594,2610,2634,2660,2664,2684,2690,2694,2700,2714,2730,2754,2792,2820,2844,2880,2904,2940,2954,
    2964,3000,3024,3080,3084,3090,3164,3204,3254,3300,3330,3360,3414,3470,3534,3720,3780,4464]

def cover : List ℕ → ℕ
  | [] => 0
  | d :: ds => ((grid <<< d) &&& (grid >>> d)) ||| cover ds

def targets := geom 2 522056 <<< 1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked : ((cover offsets ||| 127) &&& targets) = targets := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem valid : offsets.all (fun d => decide (2 ≤ d) && decide (d ≤ 4464) &&
    grid.testBit (d-1)) = true := by decide +kernel

theorem recover (ds : List ℕ) (c : ℕ) (h : (cover ds).testBit c = true) :
    ∃ d ∈ ds, d ≤ c ∧ grid.testBit (c-d) = true ∧ grid.testBit (c+d) = true := by
  induction ds with
  | nil => simp [cover] at h
  | cons d ds ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at h
    rcases h with ⟨⟨a,b⟩,e⟩ | h
    · exact ⟨d,List.mem_cons_self,a,b,by simpa [add_comm] using e⟩
    obtain ⟨e,mem,E⟩ := ih h
    exact ⟨e,List.mem_cons_of_mem _ mem,E⟩

theorem prefixRange : ∀ n : ℕ, 3 < n → n ≤ 522056 →
    ∃ d : ℕ, 2 ≤ d ∧ d < 2*n-1 ∧ d ≤ 4464 ∧ (d-1).Prime ∧
      (2*n-1-d).Prime ∧ (2*n-1+d).Prime := by
  intro n hn hi
  let c := 2*n-1
  have B : targets.testBit c = true := by
    rw [targets,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by decide)]
    unfold c
    omega
  have H := congrArg (fun x : ℕ => x.testBit c) checked
  have E : (127:ℕ).testBit c = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 127 < (2:ℕ)^7)
      (Nat.pow_le_pow_right (by decide) (by unfold c;omega : 7 ≤ c)))
  simp only [Nat.testBit_and,Nat.testBit_or,B,E,Bool.or_false,Bool.and_true] at H
  obtain ⟨d,mem,le,left,right⟩ := recover offsets c H
  have h := List.all_eq_true.mp valid d mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have p := (hit (c-d) (by unfold c;omega)).mp left
  have q := (hit (c+d) (by unfold c;omega)).mp right
  have := p.two_le
  exact ⟨d,h.1.1,by change d < c;omega,h.1.2,(hit _ (by omega : d-1 ≤ 1048575)).mp h.2,p,q⟩

end PrimeGrid

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R2_H1_R2.H1 := PrimeGrid.prefixRange
