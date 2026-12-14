import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R3
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset

/-!
Shared certificates across whole bands of lengths for the divisor
condition in weak Grimm. The generic divisor and counting lemmas are
from @jfpvazquez95, Grimm.grimm_conjecture_weak.R1.H1.R1 (PR 16614).
See also GrimmBounded and desk note 889057 by @inha-go.
-/
namespace SharedBands
def counts (M start len : ℕ) : ℕ :=
  (List.range len).countP fun i => M % (start+i) == 0

def check (b M C U d : ℕ) : Bool :=
  if d ≤ U then true else decide (counts M (d-(b-1)) (2*b-1) ≤ C)
def divs (pe : List (ℕ × ℕ)) :=
  pe.foldr (fun x ds =>
    (List.range (x.2+1)).flatMap fun e => ds.map (fun v => x.1^e * v)) [1]
def row (pe : List (ℕ × ℕ)) (b M C U d : ℕ) : Bool :=
  (divs pe).all fun e => check b M C U (d*e)

-- Avoid repeatedly running the generic primality decision procedure.
-- Above 112 a single gcd detects every composite up to 112 squared.
def primeTest (r : ℕ) :=
  if r ≤ 112 then decide r.Prime else decide (r ≤ 112^2 ∧ r.gcd (Nat.factorial 112) = 1)

lemma primeTest_ok (r : ℕ) (h : primeTest r = true) : r.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  obtain ⟨hl,hg⟩ := of_decide_eq_true h
  by_contra hn
  have hp := Nat.minFac_prime (by omega : r ≠ 1)
  have he := Nat.minFac_sq_le_self (by omega : 0 < r) hn
  have hd := Nat.dvd_factorial hp.pos (by nlinarith : r.minFac ≤ 112)
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd r) hd)

def near (a b M C U : ℕ) : ℕ → List (ℕ × Bool) → Bool
  | start, [] => decide (U < start)
  | start, (r,t)::rs =>
    (if t then (primeTest r && decide (r < start+a))
          else decide (counts M start (r-start+b) ≤ C)) &&
      near a b M C U (r+1) rs

/-- A divisor of a product of prime powers occurs in the list of products obtained by
lowering the exponents. -/
private theorem mem_divisor_products (pe : List (ℕ × ℕ)) (d : ℕ)
    (hp : ∀ x ∈ pe, x.1.Prime)
    (hd : d ∣ (pe.map fun x => x.1 ^ x.2).prod) :
    d ∈ pe.foldr (fun x ds =>
      (List.range (x.2 + 1)).flatMap fun e => ds.map (fun a => x.1 ^ e * a)) [1] := by
  induction pe generalizing d with
  | nil => simpa using hd
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (hp x (by simp))).mp ha
    refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, ih b (by
      intro y hy
      exact hp y (List.mem_cons_of_mem x hy)) hb, rfl⟩

/-- Taking a sufficiently high power of the lcm accounts for every small-prime exponent
that can occur in a smooth number below the given bound. -/
private theorem smooth_dvd_lcm_pow (m k bound : ℕ) (hm : m ∈ Nat.smoothNumbers (k + 1))
    (hb : m ≤ bound) :
    m ∣ ((Finset.Ico 1 (k + 1)).lcm id) ^ Nat.log 2 bound := by
  let L := (Finset.Ico 1 (k + 1)).lcm id
  have hL : L ≠ 0 := by
    simp [L, Finset.lcm_eq_zero_iff]
  rw [← Nat.factorization_le_iff_dvd hm.1 (pow_ne_zero _ hL)]
  intro p
  rw [Nat.factorization_pow]
  change m.factorization p ≤ Nat.log 2 bound * L.factorization p
  by_cases hp0 : m.factorization p = 0
  · simp [hp0]
  have hpp : p.Prime := by
    by_contra h
    exact hp0 (Nat.factorization_eq_zero_of_not_prime m h)
  have hpk : p < k + 1 := Nat.mem_smoothNumbers'.mp hm p hpp
    (Nat.dvd_of_factorization_pos hp0)
  have hpL : p ∣ L := Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨hpp.one_le, hpk⟩)
  have hpLf : 1 ≤ L.factorization p := (hpp.pow_dvd_iff_le_factorization hL).mp (by
    simpa using hpL)
  have hp_pow : 2 ^ m.factorization p ≤ bound :=
    (Nat.pow_le_pow_left hpp.two_le _).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1) (Nat.ordProj_dvd m p)).trans hb)
  have hexp := Nat.le_log_of_pow_le (by decide : 1 < 2) hp_pow
  exact hexp.trans (by simpa using Nat.mul_le_mul_left (Nat.log 2 bound) hpLf)

private theorem smooth_count_le_range_count (n k start width M : ℕ)
    (hstart : start ≤ n) (hwidth : n + k ≤ start + width)
    (hdiv : ∀ i : Fin k, n + i ∈ Nat.smoothNumbers (k + 1) → n + i ∣ M) :
    (Finset.univ.filter (fun i : Fin k => n + i ∈ Nat.smoothNumbers (k + 1))).card ≤
      (List.range width).countP (fun i => M % (start + i) == 0) := by
  let pred := fun i => M % (start + i) == 0
  change _ ≤ (List.range width).countP pred
  have hr : (List.range width).toFinset = Finset.range width := by
    ext i
    simp
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter pred), List.toFinset_filter, hr]
  apply Finset.card_le_card_of_injOn (fun i : Fin k => n + i.1 - start)
  · intro i hi
    have his := (Finset.mem_filter.mp hi).2
    have hik := i.2
    have heq : start + (n + i.1 - start) = n + i.1 := by omega
    simp [pred, heq, Nat.mod_eq_zero_of_dvd (hdiv i his), show n + i.1 - start < width by omega]
  · intro i _ j _ hij
    change n + i.1 - start = n + j.1 - start at hij
    exact Fin.ext (by omega)


lemma near_ok (a b M C U n k : ℕ) (hlo : a ≤ k) (hhi : k ≤ b)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime)
    (hdiv : ∀ i : Fin k, n+i ∈ Nat.smoothNumbers (k+1) → n+i ∣ M)
    (hu : n ≤ U) (xs : List (ℕ × Bool)) (start : ℕ) (hs : start ≤ n)
    (ht : near a b M C U start xs = true) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤ C := by
  induction xs generalizing start with
  | nil => simp [near] at ht; omega
  | cons v xs ih =>
    obtain ⟨r,t⟩ := v
    rw [near, Bool.and_eq_true] at ht
    by_cases h : r<n
    · exact ih (r+1) (by omega) ht.2
    have hc := ht.1
    cases t with
    | false =>
      simp only [Bool.false_eq_true,if_false,decide_eq_true_eq] at hc
      exact (smooth_count_le_range_count n k start (r-start+b) M hs (by omega) hdiv).trans hc
    | true =>
      simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hc
      have hh := hcomp ⟨r-n,by omega⟩
      change ¬ (n+(r-n)).Prime at hh
      rw [show n+(r-n)=r by omega] at hh
      exact (hh (primeTest_ok _ hc.1)).elim

lemma band {n k a b : ℕ} (hlo : a ≤ k) (hhi : k ≤ b) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime)
    (l r : List (ℕ × ℕ)) (M C U : ℕ) (xs : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1.Prime) (hr : ∀ x ∈ r, x.1.Prime)
    (hL : (l.map fun x => x.1 ^ x.2).prod * (r.map fun x => x.1 ^ x.2).prod =
      (Finset.Ico 1 b).lcm id)
    (hM : M = ((Finset.Ico 1 (b+1)).lcm id)^Nat.log 2 ((Finset.Ico 1 b).lcm id+b))
    (hC : C = Nat.primeCounting a)
    (hnear : near a b M C U (a+1) xs = true)
    (hfar : ∀ d ∈ divs l, row r b M C U d = true) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  obtain ⟨j,hj⟩ := hd
  have hjlt := j.isLt
  have hdiv : n+j ∣ (Finset.Ico 1 b).lcm id :=
    hj.trans (Finset.lcm_mono (Finset.Ico_subset_Ico_right hhi))
  have hpos : (Finset.Ico 1 b).lcm id ≠ 0 := by simp [Finset.lcm_eq_zero_iff]
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdiv
  have hdiv' : ∀ i : Fin k, n+i ∈ Nat.smoothNumbers (k+1) → n+i ∣ M := by
    intro i hi
    rw [hM]
    apply smooth_dvd_lcm_pow _ _ _ (Nat.smoothNumbers_mono (Nat.succ_le_succ hhi) hi)
    have := i.isLt
    omega
  apply le_trans _ (hC.trans_le (Nat.monotone_primeCounting hlo))
  by_cases hu : n ≤ U
  · exact near_ok a b M C U n k hlo hhi hcomp hdiv' hu xs (a+1) (by omega) hnear
  rw [← hL] at hdiv
  obtain ⟨d,e,hd,he,hde⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hh := List.all_eq_true.mp (hfar d (mem_divisor_products l d hl hd)) e
    (mem_divisor_products r e hr he)
  change check b M C U (d*e) = true at hh
  rw [← hde,check,if_neg (by omega : ¬ n+j.val ≤ U),decide_eq_true_eq] at hh
  exact (smooth_count_le_range_count n k (n+j.val-(b-1)) (2*b-1) M
    (by omega) (by omega) hdiv').trans hh

private def M10 : ℕ := 26025911496654066176281804800000000000
private def blocks10 : List (ℕ × Bool) := [(13,true),(19,true),(23,true),(31,true),(37,true),(43,true),(47,true),(53,true),(61,true),(67,true),(73,true),(80,false),(88,false),(95,false),(103,true),(115,false),(125,false),(134,false),(140,false),(152,false),(170,false),(186,false),(200,false),(230,false),(242,false),(246,false),(270,false)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem small10 : near 8 10 M10 4 252 9 blocks10 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row10_1 : row [(2,3),(3,2),(5,1),(7,1)] 10 M10 4 252 1 = true := by decide +kernel

theorem upto10 (n k : ℕ) (hlo : 8 ≤ k) (hhi : k ≤ 10) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  refine band hlo hhi hkn hd hcomp [] [(2,3),(3,2),(5,1),(7,1)] M10 4 252 blocks10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) small10 ?_
  intro d hd'
  rw [show divs [] = [1] by decide +kernel] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  exact row10_1

private def M12 : ℕ := 158163098028668242656275643717608526012244977254400000000000000
private def blocks12 : List (ℕ × Bool) := [(19,true),(29,true),(37,true),(47,true),(53,true),(61,true),(71,true),(79,true),(89,true),(97,true),(107,true),(113,false),(120,false),(131,true),(139,true),(149,true),(157,true),(167,true),(180,false),(198,false),(213,false),(228,false),(239,true),(241,true),(251,true),(268,false),(285,false),(303,false),(324,false),(348,false),(366,false),(384,false),(408,false),(438,false),(468,false),(488,false),(513,false)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem small12 : near 11 12 M12 5 495 12 blocks12 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row12_1 : row [(2,3),(3,2),(5,1),(7,1),(11,1)] 12 M12 5 495 1 = true := by decide +kernel

theorem upto12 (n k : ℕ) (hlo : 11 ≤ k) (hhi : k ≤ 12) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  refine band hlo hhi hkn hd hcomp [] [(2,3),(3,2),(5,1),(7,1),(11,1)] M12 5 495 blocks12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) small12 ?_
  intro d hd'
  rw [show divs [] = [1] by decide +kernel] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  exact row12_1

private def M16 : ℕ := 2752950042644676735651852925840270305814479113162370734108919857918630833113781254488064000000000000000000
private def blocks16 : List (ℕ × Bool) := [(23,true),(31,true),(43,true),(53,true),(61,true),(73,true),(83,true),(89,true),(101,true),(113,true),(114,false),(127,true),(139,true),(151,true),(163,true),(173,true),(181,true),(193,true),(200,false),(215,false),(227,true),(239,true),(251,true),(263,true),(272,false),(283,true),(296,false),(308,false),(320,false),(334,false),(347,true),(359,false),(369,false),(380,false),(389,false),(404,false),(425,false),(439,false),(452,false),(474,false),(488,false),(504,false),(524,false),(544,false),(569,false),(589,false),(614,false),(632,false),(659,false),(684,false),(704,false),(734,false)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem small16 : near 13 16 M16 6 715 14 blocks16 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row16_1 : row [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1)] 16 M16 6 715 1 = true := by decide +kernel

theorem upto16 (n k : ℕ) (hlo : 13 ≤ k) (hhi : k ≤ 16) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  refine band hlo hhi hkn hd hcomp [] [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1)] M16 6 715 blocks16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) small16 ?_
  intro d hd'
  rw [show divs [] = [1] by decide +kernel] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl
  exact row16_1

private def M20 : ℕ := 8094044700707142845897621228841483375125934883475199477361096225697942663833017061553842340697282458405182431956635597345358083840821746848518398903935632378476549278043355419485406523080892047425536000000000000000000000000000
private def blocks20 : List (ℕ × Bool) := [(29,true),(43,true),(53,true),(67,true),(79,true),(89,true),(103,true),(113,true),(127,true),(139,true),(151,true),(163,true),(173,true),(181,true),(193,true),(199,true),(211,true),(223,true),(233,true),(241,true),(251,true),(263,true),(277,true),(283,true),(293,true),(307,true),(317,true),(331,true),(337,true),(349,true),(359,true),(373,true),(383,true),(397,true),(409,true),(421,true),(433,true),(443,true),(457,true),(467,true),(479,true),(491,true),(503,true),(509,true),(523,true),(526,false),(541,true),(550,false),(563,true),(577,true),(587,true),(601,true),(613,true),(620,false),(631,true),(643,false),(653,true),(661,true),(673,true),(683,true),(694,false),(709,true),(719,true),(733,true),(745,false),(757,true),(772,false),(796,false),(812,false),(827,true),(839,true),(853,true),(863,true),(877,true),(890,false),(904,false),(919,true),(932,false),(948,false),(955,false),(968,false),(983,true),(1000,false),(1013,true),(1025,false),(1039,true),(1051,false),(1063,false),(1069,false),(1072,false),(1087,true),(1102,false),(1124,false),(1136,false),(1156,false),(1180,false),(1195,false),(1205,false),(1217,true),(1234,false),(1255,false),(1276,false),(1300,false),(1324,false),(1340,false),(1352,false),(1367,true),(1384,false),(1410,false),(1432,false),(1447,true),(1465,false),(1500,false),(1520,false),(1540,false),(1576,false),(1605,false),(1630,false),(1660,false),(1674,false),(1690,false),(1708,false),(1730,false),(1762,false),(1785,false),(1816,false),(1850,false),(1870,false),(1891,false),(1918,false),(1940,false),(1975,false),(1996,false),(2020,false),(2037,false),(2060,false),(2105,false),(2136,false),(2158,false),(2177,false),(2190,false),(2224,false),(2260,false),(2279,false),(2293,true),(2332,false),(2374,false),(2400,false),(2430,false),(2450,false),(2480,false),(2515,false),(2540,false),(2564,false),(2598,false),(2632,false),(2668,false),(2700,false),(2730,false),(2780,false),(2830,false),(2868,false),(2892,false),(2920,false)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem small20 : near 15 20 M20 6 2907 16 blocks20 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row20_1 : row [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] 20 M20 6 2907 1 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row20_2 : row [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] 20 M20 6 2907 2 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row20_4 : row [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] 20 M20 6 2907 4 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row20_8 : row [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] 20 M20 6 2907 8 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row20_16 : row [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] 20 M20 6 2907 16 = true := by decide +kernel

theorem upto20 (n k : ℕ) (hlo : 15 ≤ k) (hhi : k ≤ 20) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  refine band hlo hhi hkn hd hcomp [(2,4)] [(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] M20 6 2907 blocks20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) small20 ?_
  intro d hd'
  rw [show divs [(2,4)] = [1,2,4,8,16] by decide +kernel] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl | rfl | rfl | rfl | rfl
  · exact row20_1
  · exact row20_2
  · exact row20_4
  · exact row20_8
  · exact row20_16

private def M28 : ℕ := 373572490163804860470665039009803759306417117504984408849825041165582716216509637809618732579491310322918113282872950186195655088676314921538178605714364843689636058147282144005971246295641230312715856133214803676991057332296808832527303042371228273069715088709043200291181670890294356526955356536022773242760768390168576000000000000000000000000000000000000000000000000000000000000000000000000
private def blocks28 : List (ℕ × Bool) := [(41,true),(61,true),(79,true),(97,true),(113,true),(131,true),(151,true),(167,true),(181,true),(199,true),(211,true),(229,true),(241,true),(257,true),(277,true),(293,true),(313,true),(331,true),(349,true),(367,true),(383,true),(401,true),(421,true),(439,true),(457,true),(467,true),(487,true),(503,true),(523,true),(541,true),(557,true),(577,true),(593,true),(613,true),(631,true),(647,true),(661,true),(677,true),(691,true),(709,true),(727,true),(743,true),(761,true),(773,true),(788,false),(809,true),(829,true),(839,true),(859,true),(877,true),(887,true),(907,true),(919,true),(937,true),(953,true),(971,true),(991,true),(1009,true),(1021,true),(1039,true),(1051,true),(1069,true),(1087,true),(1103,true),(1123,true),(1129,true),(1145,false),(1163,true),(1181,true),(1201,true),(1220,false),(1237,true),(1252,false),(1264,false),(1283,true),(1303,true),(1322,false),(1337,false),(1349,false),(1367,true),(1381,true),(1416,false),(1433,true),(1453,true),(1471,true),(1492,false),(1511,true),(1531,true),(1549,true),(1572,false),(1589,false),(1610,false),(1636,false),(1662,false),(1673,false),(1693,true),(1709,true),(1723,true),(1741,true),(1759,true),(1777,true),(1796,false),(1831,false),(1847,false),(1867,true),(1892,false),(1916,false),(1933,true),(1961,false),(1996,false),(2020,false),(2039,true),(2062,false),(2088,false),(2114,false),(2148,false),(2169,false),(2180,false),(2195,false),(2222,false),(2249,false),(2269,true),(2287,true),(2318,false),(2366,false),(2392,false),(2420,false),(2447,false),(2471,false),(2502,false),(2532,false),(2556,false),(2590,false),(2618,false),(2645,false),(2672,false),(2702,false),(2726,false),(2755,false),(2807,false),(2852,false),(2876,false),(2897,false),(2917,true),(2964,false),(3008,false),(3050,false),(3092,false),(3122,false),(3146,false),(3183,false),(3212,false),(3239,false),(3284,false),(3332,false),(3374,false),(3404,false),(3468,false),(3521,false),(3556,false),(3602,false),(3668,false),(3698,false),(3729,false),(3772,false),(3822,false),(3860,false),(3892,false),(3943,false),(3976,false),(4020,false),(4068,false),(4112,false),(4152,false),(4196,false),(4228,false),(4284,false),(4328,false),(4349,true),(4372,false),(4418,false)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem small28 : near 21 28 M28 8 4389 22 blocks28 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_1 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 1 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_3 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 3 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_9 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 9 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_27 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 27 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_2 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 2 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_6 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 6 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_18 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 18 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_54 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 54 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_4 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 4 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_12 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 12 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_36 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 36 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_108 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 108 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_8 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 8 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_24 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 24 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_72 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 72 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_216 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 216 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_16 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 16 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_48 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 48 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_144 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 144 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row28_432 : row [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] 28 M28 8 4389 432 = true := by decide +kernel

theorem upto28 (n k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 28) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  refine band hlo hhi hkn hd hcomp [(2,4),(3,3)] [(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] M28 8 4389 blocks28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) small28 ?_
  intro d hd'
  rw [show divs [(2,4),(3,3)] = [1,3,9,27,2,6,18,54,4,12,36,108,8,24,72,216,16,48,144,432] by decide +kernel] at hd'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row28_1
  · exact row28_3
  · exact row28_9
  · exact row28_27
  · exact row28_2
  · exact row28_6
  · exact row28_18
  · exact row28_54
  · exact row28_4
  · exact row28_12
  · exact row28_36
  · exact row28_108
  · exact row28_8
  · exact row28_24
  · exact row28_72
  · exact row28_216
  · exact row28_16
  · exact row28_48
  · exact row28_144
  · exact row28_432

theorem upto (n k : ℕ) (hk : 8 ≤ k) (hmax : k ≤ 28) (hkn : k < n)
    (hd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, ¬ (n + i).Prime) :
    (Finset.univ.filter (fun j : Fin k => n+j ∈ Nat.smoothNumbers (k+1))).card ≤
      Nat.primeCounting k := by
  by_cases h10 : k ≤ 10
  · exact upto10 n k (by omega) h10 hkn hd hcomp
  by_cases h12 : k ≤ 12
  · exact upto12 n k (by omega) h12 hkn hd hcomp
  by_cases h16 : k ≤ 16
  · exact upto16 n k (by omega) h16 hkn hd hcomp
  by_cases h20 : k ≤ 20
  · exact upto20 n k (by omega) h20 hkn hd hcomp
  exact upto28 n k (by omega) hmax hkn hd hcomp

end SharedBands

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R3.H1 :=
  SharedBands.upto
