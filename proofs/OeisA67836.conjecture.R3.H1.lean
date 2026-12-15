import OMAReductions.R_OeisA67836_conjecture_R3

import Mathlib

open OeisA67836
namespace BussPrefix
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/oeis-a087200.R1.H1.lean#L12-L156 (via LTS Wiki)
-- Pratt checker adapted there from proofs/oeis-a015762.lean by Raimo33, Apache-2.0.
private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private theorem powModAux_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e ≤ fuel → powModAux a m fuel e = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := Nat.eq_zero_of_le_zero he
    subst e
    simp [powModAux]
  | succ fuel ih =>
    intro e he
    rw [powModAux]
    split_ifs with h0 heven
    · subst e
      simp
    · have hhalf : e / 2 ≤ fuel := by omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      have hpow : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
        calc
          a ^ e = a ^ (e / 2 + e / 2) := congrArg (fun n : ℕ => a ^ n) heq
          _ = _ := Nat.pow_add _ _ _
      dsimp only
      rw [hpow]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hhalf : e / 2 ≤ fuel := by omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      dsimp only
      have hpow : a ^ e = (a ^ (e / 2) * a ^ (e / 2)) * a := by
        calc
          a ^ e = a ^ (e / 2 + e / 2 + 1) := congrArg (fun n : ℕ => a ^ n) heq
          _ = _ := by rw [Nat.pow_succ, Nat.pow_add]
      rw [hpow]
      simp only [Nat.mul_mod, Nat.mod_mod]

private def powMod (a e m : ℕ) : ℕ := powModAux a m e e

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m :=
  powModAux_eq a m e e (Nat.le_refl e)

private def prodPow (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun qc => qc.1 ^ qc.2)).prod

private lemma prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ qc ∈ L, qc.1.Prime) → q ∣ prodPow L → ∃ qc ∈ L, q = qc.1
  | [], _, hdvd => by
    simp only [prodPow, List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hq.ne_one
  | qc :: t, hall, hdvd => by
    simp only [prodPow, List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have h1' : q ∣ qc.1 := hq.dvd_of_dvd_pow h1
      have hqp : qc.1.Prime := hall qc (by simp)
      exact ⟨qc, by simp, (Nat.prime_dvd_prime_iff_eq hq hqp).mp h1'⟩
    · obtain ⟨x, hx, heq⟩ := prime_dvd_prodPow hq (fun y hy => hall y (by simp [hy])) h2
      exact ⟨x, by simp [hx], heq⟩

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun d => decide (d < 2) || decide (p % d ≠ 0))

private theorem trialPrime_sound {p : ℕ} (h : trialPrime p = true) : p.Prime := by
  unfold trialPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, ?_⟩
  intro d hd hs hdiv
  have ht := h.2 d (List.mem_range.mpr (by omega))
  rcases ht with ht | ht
  · omega
  · exact ht (Nat.mod_eq_zero_of_dvd hdiv)

private def known (verified : List ℕ) (p : ℕ) : Bool :=
  if p < 1000 then trialPrime p else verified.contains p

private theorem known_sound {verified : List ℕ} (hv : ∀ q ∈ verified, q.Prime)
    {p : ℕ} (h : known verified p = true) : p.Prime := by
  unfold known at h
  split_ifs at h
  · exact trialPrime_sound h
  · exact hv p (List.contains_iff_mem.mp h)

private def checkPrattEntry (verified : List ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let p := e.1
  let a := e.2.1
  let facs := e.2.2
  decide (2 ≤ p) &&
  decide (prodPow facs = p - 1) &&
  facs.all (fun qc => known verified qc.1) &&
  decide (powMod a (p - 1) p = 1) &&
  facs.all (fun qc => decide (powMod a ((p - 1) / qc.1) p ≠ 1))

private theorem checkPrattEntry_sound {verified : List ℕ} (hv : ∀ q ∈ verified, q.Prime)
    {e : ℕ × ℕ × List (ℕ × ℕ)} (hc : checkPrattEntry verified e = true) : e.1.Prime := by
  unfold checkPrattEntry at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨hp2, hprod⟩, hmem⟩, ha1⟩, hane⟩
  have : NeZero e.1 := ⟨by omega⟩
  have : Fact (1 < e.1) := ⟨by omega⟩
  apply lucas_primality e.1 (e.2.1 : ZMod e.1)
  · have hpow : e.2.1 ^ (e.1 - 1) % e.1 = 1 := by rw [← powMod_eq]; exact ha1
    apply ZMod.val_injective e.1
    rw [← Nat.cast_pow, ZMod.val_natCast, hpow, ZMod.val_one]
  · intro q hq hqdvd
    have hallp : ∀ qc ∈ e.2.2, qc.1.Prime := fun qc hqc => known_sound hv (hmem qc hqc)
    rw [← hprod] at hqdvd
    obtain ⟨qc, hqc, rfl⟩ := prime_dvd_prodPow hq hallp hqdvd
    have hne : e.2.1 ^ ((e.1 - 1) / qc.1) % e.1 ≠ 1 := by
      rw [← powMod_eq]; exact hane qc hqc
    intro heq
    apply hne
    have hval := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval

private def checkPrattList : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | verified, e :: rest => checkPrattEntry verified e && checkPrattList (e.1 :: verified) rest

private theorem checkPrattList_sound :
    ∀ (verified : List ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      (∀ q ∈ verified, q.Prime) → checkPrattList verified L = true → ∀ e ∈ L, e.1.Prime
  | _, [], _, _, _, h => by simp at h
  | verified, e :: rest, hv, hc, x, hx => by
    simp only [checkPrattList, Bool.and_eq_true] at hc
    have he : e.1.Prime := checkPrattEntry_sound hv hc.1
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact he
    · apply checkPrattList_sound (e.1 :: verified) rest ?_ hc.2 x hrest
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact he
      · exact hv q hq'

private def cert : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(2741,2,[(2,2),(5,1),(137,1)]),
(30047,5,[(2,1),(83,1),(181,1)]),
(2659,2,[(2,1),(3,1),(443,1)]),
(510529,11,[(2,6),(3,1),(2659,1)]),
(9699713,5,[(2,7),(11,1),(83,2)]),
(3821,3,[(2,2),(5,1),(191,1)]),
(223092907,2,[(2,1),(3,1),(37,1),(263,1),(3821,1)]),
(2539,2,[(2,1),(3,3),(47,1)]),
(12601,11,[(2,3),(3,2),(5,2),(7,1)]),
(8254436263,13,[(2,1),(3,1),(43,1),(2539,1),(12601,1)]),
(135043,2,[(2,1),(3,1),(71,1),(317,1)]),
(540173,2,[(2,2),(135043,1)]),
(10803461,2,[(2,2),(5,1),(540173,1)]),
(518566129,29,[(2,4),(3,1),(10803461,1)]),
(602573841899,2,[(2,1),(7,1),(83,1),(518566129,1)]),
(118717,5,[(2,2),(3,1),(13,1),(761,1)]),
(17474641414261,6,[(2,2),(3,1),(5,1),(71,1),(109,1),(317,1),(118717,1)]),
(2389,2,[(2,2),(3,1),(199,1)]),
(1543,5,[(2,1),(3,1),(257,1)]),
(18517,6,[(2,2),(3,1),(1543,1)]),
(24153463699,2,[(2,1),(3,1),(7,1),(13,1),(2389,1),(18517,1)]),
(541713883841173,2,[(2,2),(3,2),(7,1),(89,1),(24153463699,1)]),
(9203,2,[(2,1),(43,1),(107,1)]),
(640039,3,[(2,1),(3,1),(7,3),(311,1)]),
(49772856848651,2,[(2,1),(5,2),(13,2),(9203,1),(640039,1)]),
(23293697005168669,2,[(2,2),(3,2),(13,1),(49772856848651,1)]),
(124337,3,[(2,4),(19,1),(409,1)]),
(746023,3,[(2,1),(3,1),(124337,1)]),
(35527,3,[(2,1),(3,1),(31,1),(191,1)]),
(1207919,11,[(2,1),(17,1),(35527,1)]),
(2415839,17,[(2,1),(1207919,1)]),
(1840202063408318663,5,[(2,1),(13,1),(173,1),(227,1),(746023,1),(2415839,1)]),
(1579,3,[(2,1),(3,1),(263,1)]),
(15791,29,[(2,1),(5,1),(1579,1)]),
(31583,5,[(2,1),(15791,1)]),
(1259,2,[(2,1),(17,1),(37,1)]),
(531299,2,[(2,1),(211,1),(1259,1)]),
(1062599,13,[(2,1),(531299,1)]),
(12041,3,[(2,3),(5,1),(7,1),(43,1)]),
(24083,2,[(2,1),(12041,1)]),
(288997,2,[(2,2),(3,1),(24083,1)]),
(726538459,10,[(2,1),(3,1),(419,1),(288997,1)]),
(97530709360640886413,2,[(2,2),(31583,1),(1062599,1),(726538459,1)]),
(1593341,2,[(2,2),(5,1),(7,1),(19,1),(599,1)]),
(3319,6,[(2,1),(3,1),(7,1),(79,1)]),
(39829,6,[(2,2),(3,1),(3319,1)]),
(6737,3,[(2,4),(421,1)]),
(741071,21,[(2,1),(5,1),(11,1),(6737,1)]),
(59032233719,7,[(2,1),(39829,1),(741071,1)]),
(8095048876933193565457,5,[(2,4),(3,1),(11,1),(163,1),(1593341,1),(59032233719,1)]),
(35933,2,[(2,2),(13,1),(691,1)]),
(1021,10,[(2,2),(3,1),(5,1),(17,1)]),
(18379,3,[(2,1),(3,2),(1021,1)]),
(1061,2,[(2,2),(5,1),(53,1)]),
(16427,2,[(2,1),(43,1),(191,1)]),
(17429047001,3,[(2,3),(5,3),(1061,1),(16427,1)]),
(1509387679165457849,3,[(2,3),(19,1),(31,1),(18379,1),(17429047001,1)]),
(542368274754523968881171,2,[(2,1),(5,1),(35933,1),(1509387679165457849,1)]),
(46807,3,[(2,1),(3,1),(29,1),(269,1)]),
(18688069207,3,[(2,1),(3,2),(41,1),(541,1),(46807,1)]),
(1399661631327473,3,[(2,4),(31,1),(151,1),(18688069207,1)]),
(2219863347285372179,2,[(2,1),(13,1),(61,1),(1399661631327473,1)]),
(4439726694570744359,29,[(2,1),(2219863347285372179,1)]),
(22237099264935482724126377,3,[(2,3),(23,1),(163,1),(167,1),(4439726694570744359,1)]),
(2029,2,[(2,2),(3,1),(13,2)]),
(36929,3,[(2,6),(577,1)]),
(21107,2,[(2,1),(61,1),(173,1)]),
(379927,5,[(2,1),(3,2),(21107,1)]),
(79024817,3,[(2,4),(13,1),(379927,1)]),
(2797,2,[(2,2),(3,1),(233,1)]),
(1931,2,[(2,1),(5,1),(193,1)]),
(3863,5,[(2,1),(1931,1)]),
(22063424063,5,[(2,1),(1021,1),(2797,1),(3863,1)]),
(1045143665451967688033937689,3,[(2,3),(2029,1),(36929,1),(79024817,1),(22063424063,1)]),
(20407,5,[(2,1),(3,1),(19,1),(179,1)]),
(35018413,2,[(2,2),(3,1),(11,1),(13,1),(20407,1)]),
(87384961,17,[(2,7),(3,3),(5,1),(13,1),(389,1)]),
(653607569,3,[(2,4),(17,1),(29,1),(41,1),(43,1),(47,1)]),
(413079983609,3,[(2,3),(79,1),(653607569,1)]),
(72193956515106208499,2,[(2,1),(87384961,1),(413079983609,1)]),
(187080716115902216158074814439,7,[(2,1),(37,1),(35018413,1),(72193956515106208499,1)]),
(33151511,7,[(2,1),(5,1),(7,1),(23,1),(59,1),(349,1)]),
(1060848353,3,[(2,5),(33151511,1)]),
(33893,2,[(2,2),(37,1),(229,1)]),
(238109,2,[(2,2),(13,1),(19,1),(241,1)]),
(20009453,2,[(2,2),(37,1),(353,1),(383,1)]),
(40018907,2,[(2,1),(20009453,1)]),
(7751081214892023817,10,[(2,3),(3,1),(33893,1),(238109,1),(40018907,1)]),
(27875026701269430207553147329391,6,[(2,1),(3,1),(5,1),(113,1),(1060848353,1),(7751081214892023817,1)]),
(1237,2,[(2,2),(3,1),(103,1)]),
(98017,7,[(2,5),(3,1),(1021,1)]),
(4407628457,3,[(2,3),(7,1),(11,1),(73,1),(98017,1)]),
(7177,10,[(2,3),(3,1),(13,1),(23,1)]),
(19391,11,[(2,1),(5,1),(7,1),(277,1)]),
(150901,2,[(2,2),(3,1),(5,2),(503,1)]),
(4200154501101401,3,[(2,3),(5,2),(7177,1),(19391,1),(150901,1)]),
(75602781019825219,14,[(2,1),(3,2),(4200154501101401,1)]),
(2268083430594756571,2,[(2,1),(3,1),(5,1),(75602781019825219,1)]),
(5045379832929766867567119666587113,7,[(2,3),(3,1),(17,1),(1237,1),(4407628457,1),(2268083430594756571,1)]),
(98057,3,[(2,3),(7,1),(17,1),(103,1)]),
(11178499,3,[(2,1),(3,1),(19,1),(98057,1)]),
(1019,2,[(2,1),(509,1)]),
(73693,2,[(2,2),(3,2),(23,1),(89,1)]),
(450559003,3,[(2,1),(3,1),(1019,1),(73693,1)]),
(33749,2,[(2,2),(11,1),(13,1),(59,1)]),
(1171,2,[(2,1),(3,2),(5,1),(13,1)]),
(14447,5,[(2,1),(31,1),(233,1)]),
(23481402557,2,[(2,2),(347,1),(1171,1),(14447,1)]),
(147400137010691899,2,[(2,1),(3,1),(31,1),(33749,1),(23481402557,1)]),
(519674122791765987359413325658462101,2,[(2,2),(5,2),(7,1),(11178499,1),(450559003,1),(147400137010691899,1)]),
(3613,2,[(2,2),(3,1),(7,1),(43,1)]),
(57809,3,[(2,4),(3613,1)]),
(1575269,2,[(2,2),(109,1),(3613,1)]),
(486221,3,[(2,2),(5,1),(7,1),(23,1),(151,1)]),
(972443,2,[(2,1),(486221,1)]),
(5834659,3,[(2,1),(3,1),(972443,1)]),
(58346591,7,[(2,1),(5,1),(5834659,1)]),
(1050238639,3,[(2,1),(3,2),(58346591,1)]),
(3299,2,[(2,1),(17,1),(97,1)]),
(6599,13,[(2,1),(3299,1)]),
(1069039,11,[(2,1),(3,4),(6599,1)]),
(23059171231,6,[(2,1),(3,1),(5,1),(719,1),(1069039,1)]),
(34243732510700339977127,5,[(2,1),(7,1),(101,1),(1050238639,1),(23059171231,1)]),
(5502195207376638213253744960627,2,[(2,1),(3,1),(17,1),(1575269,1),(34243732510700339977127,1)]),
(36896862718215385102518346121750804189,2,[(2,2),(29,1),(57809,1),(5502195207376638213253744960627,1)]),
(670517,2,[(2,2),(7,2),(11,1),(311,1)]),
(57865617101,2,[(2,2),(5,2),(863,1),(670517,1)]),
(171469,2,[(2,2),(3,2),(11,1),(433,1)]),
(70645229,2,[(2,2),(103,1),(171469,1)]),
(22041311449,17,[(2,3),(3,1),(13,1),(70645229,1)]),
(637471,3,[(2,1),(3,4),(5,1),(787,1)]),
(1968510449,3,[(2,4),(193,1),(637471,1)]),
(1256850614456623,3,[(2,1),(3,2),(79,1),(449,1),(1968510449,1)]),
(2176914900374707721048582421183297443867,2,[(2,1),(7,1),(97,1),(57865617101,1),(22041311449,1),(1256850614456623,1)]),
(3617,3,[(2,5),(113,1)]),
(16630967,5,[(2,1),(11,2),(19,1),(3617,1)]),
(332619341,2,[(2,2),(5,1),(16630967,1)]),
(3499,2,[(2,1),(3,1),(11,1),(53,1)]),
(62983,5,[(2,1),(3,2),(3499,1)]),
(3031813,2,[(2,2),(3,2),(7,1),(53,1),(227,1)]),
(221946902479,3,[(2,1),(3,2),(7,2),(83,1),(3031813,1)]),
(10151,7,[(2,1),(5,2),(7,1),(29,1)]),
(3733,2,[(2,2),(3,1),(311,1)]),
(2209937,3,[(2,4),(37,1),(3733,1)]),
(1076787383377,5,[(2,4),(3,1),(10151,1),(2209937,1)]),
(3883489146001123395092812798963,3,[(2,1),(3,1),(43,1),(62983,1),(221946902479,1),(1076787383377,1)]),
(428852235373817421046570736973109596403157,2,[(2,2),(83,1),(332619341,1),(3883489146001123395092812798963,1)]),
(2017,5,[(2,5),(3,2),(7,1)]),
(36307,2,[(2,1),(3,2),(2017,1)]),
(580913,3,[(2,4),(36307,1)]),
(76680517,2,[(2,2),(3,1),(11,1),(580913,1)]),
(113083,2,[(2,1),(3,1),(47,1),(401,1)]),
(8663,5,[(2,1),(61,1),(71,1)]),
(17327,5,[(2,1),(8663,1)]),
(33094571,2,[(2,1),(5,1),(191,1),(17327,1)]),
(1217,3,[(2,6),(19,1)]),
(3018161,3,[(2,4),(5,1),(31,1),(1217,1)]),
(6036323,2,[(2,1),(3018161,1)]),
(18000315187,2,[(2,1),(3,1),(7,1),(71,1),(6036323,1)]),
(401119023627109,2,[(2,2),(3,2),(619,1),(18000315187,1)]),
(126097542507198274468428154309,2,[(2,2),(3,1),(7,1),(113083,1),(33094571,1),(401119023627109,1)]),
(2289174786675677474699844713325587,2,[(2,1),(29,1),(313,1),(126097542507198274468428154309,1)]),
(11936387217904584885796218845751550433216573,2,[(2,2),(17,1),(76680517,1),(2289174786675677474699844713325587,1)]),
(71618323307427509314777313074509302599299439,6,[(2,1),(3,1),(11936387217904584885796218845751550433216573,1)])]
def gaps : List ℕ := [2,3,5,7,13,11,17,19,23,37,73,29,31,43,79,53,83,67,41,47,179,149,181,103,71,59,197,167,109]

private def ruledOut (m : ℕ) :=
  decide (1000 < m ∧ Nat.gcd m (Nat.factorialBinarySplitting 1000) ≠ 1) ||
    decide (2 < m ∧ m%2 = 0) || decide (powMod 2 m m ≠ 2%m) ||
    decide (powMod 3 m m ≠ 3%m)

private def valid : ℕ → List ℕ → Bool
  | _, [] => true
  | P, d::ds =>
    decide (2 ≤ d) && known (cert.map Prod.fst) (P+d) &&
      (List.range' 2 (d-2)).all (fun i => ruledOut (P+i)) && valid (P*d) ds

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified : checkPrattList [] cert = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem runs : valid 1 gaps = true := by decide +kernel
private theorem reject_sound {m : ℕ} (h : ruledOut m = true) : ¬ m.Prime := by
  intro hp
  have : Fact m.Prime := ⟨hp⟩
  have f (b : ℕ) : powMod b m m = b%m := by
    rw [powMod_eq]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact ZMod.pow_card _)
  simp only [ruledOut,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · have hc := (hp.coprime_factorial_of_lt h.1).gcd_eq_one
    rw [Nat.factorial_eq_factorialBinarySplitting] at hc
    exact h.2 hc
  · have := hp.even_iff.mp (Nat.even_iff.mpr h.2)
    omega
  · exact h (f _)
  · exact h (f _)

private theorem known_primes : ∀ p ∈ cert.map Prod.fst, p.Prime := by
  have h := checkPrattList_sound [] cert (by simp) verified
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact h e he

private theorem covers (ds : List ℕ) (s P : ℕ) (hs : (state s).product = P)
    (hv : valid P ds = true) (p : ℕ) (hp : p ∈ ds) :
    ∃ n : ℕ, s < n ∧ n ≤ s + ds.length ∧ a n = p := by
  induction ds generalizing s P with
  | nil => simp at hp
  | cons d ds ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hd,hprime⟩,hmin⟩,hrest⟩ := hv
    have least : leastPrimeAbove (P+1) = P+d := by
      apply leastPrimeAbove_eq _ _ (by omega) (known_sound known_primes hprime)
      intro q hq hu
      have hh := List.all_eq_true.mp hmin (q-P) (List.mem_range'.mpr ⟨q-P-2, by omega, by omega⟩)
      rw [show P+(q-P)=q by omega] at hh
      exact reject_sound hh
    have next : a (s+1) = d := by
      change leastPrimeAbove ((state s).product+1) - (state s).product = d
      rw [hs,least]
      omega
    rcases List.mem_cons.mp hp with he | mem
    · exact ⟨s+1,by omega,by simp,next.trans he.symm⟩
    have prod : (state (s+1)).product = P*d :=
      show (state s).product * a (s+1) = P*d by rw [hs,next]
    obtain ⟨n,lo,hi,eq⟩ := ih (s+1) (P*d) prod hrest mem
    exact ⟨n,by omega,by rw [List.length_cons]; omega,eq⟩

theorem smallCoverage : ∀ p : ℕ, p.Prime → p ≤ 59 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 29 ∧ a n = p := by
  intro p hp le
  have ht : ∀ i : Fin 60, i.val.Prime → i.val ∈ gaps := by decide +kernel
  obtain ⟨n,lo,hi,eq⟩ := covers gaps 0 1 rfl runs p (ht ⟨p, by omega⟩ hp)
  rw [show gaps.length = 29 by rfl] at hi
  exact ⟨n,lo,by omega,eq⟩
end BussPrefix

theorem OMA.solution : OMA.R_OeisA67836_conjecture_R3.H1 := BussPrefix.smallCoverage
