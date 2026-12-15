import OMAReductions.R_oeis_a066023_R1_H2_R2

import Mathlib

/-! Seven residue classes and a finite lift test for the interior seventh-power problem. -/
namespace SeventhSieve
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



private def cert : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (35771,6,[(2,1),(5,1),(7,2),(73,1)]),
    (548591,14,[(2,1),(5,1),(7,1),(17,1),(461,1)]),
    (388111,3,[(2,1),(3,1),(5,1),(17,1),(761,1)]),
    (1711569511,11,[(2,1),(3,2),(5,1),(7,2),(388111,1)]),
    (2659,2,[(2,1),(3,1),(443,1)]),
    (297809,3,[(2,4),(7,1),(2659,1)]),
    (2069,2,[(2,2),(11,1),(47,1)]),
    (2697487717,2,[(2,2),(3,1),(7,1),(11,1),(17,1),(83,1),(2069,1)]),
    (1693,2,[(2,2),(3,2),(47,1)]),
    (3298796957,2,[(2,2),(7,1),(13,1),(53,1),(101,1),(1693,1)]),
    (2437,2,[(2,2),(3,1),(7,1),(29,1)]),
    (1069,6,[(2,2),(3,1),(89,1)]),
    (399917037031,3,[(2,1),(3,1),(5,1),(7,1),(17,1),(43,1),(1069,1),(2437,1)]),
    (14680513,15,[(2,6),(3,2),(7,1),(11,1),(331,1)]),
    (1783,10,[(2,1),(3,4),(11,1)]),
    (64189,2,[(2,2),(3,2),(1783,1)]),
    (1797293,3,[(2,2),(7,1),(64189,1)]),
    (1873,10,[(2,4),(3,2),(13,1)]),
    (4447,3,[(2,1),(3,2),(13,1),(19,1)]),
    (2293120586611,2,[(2,1),(3,2),(5,1),(7,1),(19,1),(23,1),(1873,1),(4447,1)]),
    (18217,7,[(2,3),(3,2),(11,1),(23,1)]),
    (25229,2,[(2,2),(7,1),(17,1),(53,1)]),
    (6434353703,5,[(2,1),(7,1),(18217,1),(25229,1)]),
    (5419,3,[(2,1),(3,2),(7,1),(43,1)]),
    (4363953127297,5,[(2,7),(3,1),(7,2),(127,1),(337,1),(5419,1)]),
    (3079,6,[(2,1),(3,4),(19,1)]),
    (4793,3,[(2,3),(599,1)]),
    (9587,2,[(2,1),(4793,1)]),
    (32647320539,2,[(2,1),(7,1),(79,1),(3079,1),(9587,1)]),
    (13156924369,11,[(2,4),(3,1),(7,1),(53,1),(811,1),(911,1)]),
    (779033323,2,[(2,1),(3,3),(23,1),(29,1),(43,1),(503,1)]),
    (1374214781773,2,[(2,2),(3,2),(7,2),(779033323,1)]),
    (1013,3,[(2,2),(11,1),(23,1)]),
    (2027,2,[(2,1),(1013,1)]),
    (12163,5,[(2,1),(3,1),(2027,1)]),
    (1707077051,2,[(2,1),(5,2),(7,1),(401,1),(12163,1)]),
    (30103,3,[(2,1),(3,1),(29,1),(173,1)]),
    (26654680037077,2,[(2,2),(3,1),(7,1),(13,1),(43,1),(109,1),(173,1),(30103,1)]),
    (362303,5,[(2,1),(107,1),(1693,1)]),
    (2335405139,2,[(2,1),(11,1),(293,1),(362303,1)]),
    (32695671947,2,[(2,1),(7,1),(2335405139,1)]),
    (176597,2,[(2,2),(7,2),(17,1),(53,1)]),
    (4903,3,[(2,1),(3,1),(19,1),(43,1)]),
    (49031,13,[(2,1),(5,1),(4903,1)]),
    (2745737,3,[(2,3),(7,1),(49031,1)]),
    (22397,2,[(2,2),(11,1),(509,1)]),
    (48915049,11,[(2,3),(3,1),(7,1),(13,1),(22397,1)]),
    (6869,2,[(2,2),(17,1),(101,1)]),
    (13909944809,3,[(2,3),(269,1),(941,1),(6869,1)]),
    (3115827637217,3,[(2,5),(7,1),(13909944809,1)]),
    (2687,5,[(2,1),(17,1),(79,1)]),
    (71361347,2,[(2,1),(7,2),(271,1),(2687,1)]),
    (145709,2,[(2,2),(73,1),(499,1)]),
    (1553,3,[(2,4),(97,1)]),
    (4454215139669,2,[(2,2),(7,1),(19,1),(37,1),(1553,1),(145709,1)]),
    (53593,5,[(2,3),(3,1),(7,1),(11,1),(29,1)]),
    (151285001657791,6,[(2,1),(3,1),(5,1),(7,1),(11,1),(13,1),(23,1),(61,1),(67,1),(53593,1)]),
    (1321,13,[(2,3),(3,1),(5,1),(11,1)]),
    (3581,2,[(2,2),(5,1),(179,1)]),
    (49140444389,2,[(2,2),(7,2),(53,1),(1321,1),(3581,1)]),
    (3778081,13,[(2,5),(3,1),(5,1),(17,1),(463,1)]),
    (22668487,3,[(2,1),(3,1),(3778081,1)]),
    (30023730976891,10,[(2,1),(3,1),(5,1),(7,2),(17,1),(53,1),(22668487,1)]),
    (20333,3,[(2,2),(13,1),(17,1),(23,1)]),
    (8824523,2,[(2,1),(7,1),(31,1),(20333,1)]),
    (5227,2,[(2,1),(3,1),(13,1),(67,1)]),
    (2341697,3,[(2,6),(7,1),(5227,1)]),
    (325050960571,2,[(2,1),(3,1),(5,1),(7,1),(661,1),(2341697,1)]),
    (4457,3,[(2,3),(557,1)]),
    (160453,2,[(2,2),(3,2),(4457,1)]),
    (18882750853,2,[(2,2),(3,2),(7,1),(467,1),(160453,1)]),
    (1033,5,[(2,3),(3,1),(43,1)]),
    (4133,2,[(2,2),(1033,1)]),
    (520759,3,[(2,1),(3,2),(7,1),(4133,1)]),
    (56684617151,7,[(2,1),(5,2),(7,1),(311,1),(520759,1)]),
    (4871,11,[(2,1),(5,1),(487,1)]),
    (14320741,2,[(2,2),(3,1),(5,1),(7,2),(4871,1)]),
    (3943,3,[(2,1),(3,3),(73,1)]),
    (100688449,23,[(2,6),(3,1),(7,1),(19,1),(3943,1)]),
    (83191417,15,[(2,3),(3,1),(7,2),(11,1),(59,1),(109,1)]),
    (6967,5,[(2,1),(3,4),(43,1)]),
    (439506229,6,[(2,2),(3,1),(7,1),(751,1),(6967,1)]),
    (3359,11,[(2,1),(23,1),(73,1)]),
    (67181,2,[(2,2),(5,1),(3359,1)]),
    (7248695539,2,[(2,1),(3,1),(7,2),(367,1),(67181,1)]),
    (25111,3,[(2,1),(3,4),(5,1),(31,1)]),
    (6491,2,[(2,1),(5,1),(11,1),(59,1)]),
    (317189244947,2,[(2,1),(7,1),(139,1),(6491,1),(25111,1)]),
    (1499,2,[(2,1),(7,1),(107,1)]),
    (2999,17,[(2,1),(1499,1)]),
    (881707,3,[(2,1),(3,1),(7,2),(2999,1)]),
    (148126777,5,[(2,3),(3,1),(7,1),(881707,1)]),
    (6011,2,[(2,1),(5,1),(601,1)]),
    (2753039,7,[(2,1),(229,1),(6011,1)]),
    (1519677529,7,[(2,3),(3,1),(23,1),(2753039,1)]),
    (63826456219,2,[(2,1),(3,1),(7,1),(1519677529,1)]),
    (309079,6,[(2,1),(3,2),(7,1),(11,1),(223,1)]),
    (1291,2,[(2,1),(3,1),(5,1),(43,1)]),
    (1327,3,[(2,1),(3,1),(13,1),(17,1)]),
    (1740712626676843,2,[(2,1),(3,1),(7,1),(13,1),(31,1),(173,1),(347,1),(1291,1),(1327,1)]),
    (275741,2,[(2,2),(5,1),(17,1),(811,1)]),
    (855348583,3,[(2,1),(3,1),(11,1),(47,1),(275741,1)]),
    (5651,2,[(2,1),(5,2),(113,1)]),
    (67670047795463,5,[(2,1),(7,1),(5651,1),(855348583,1)]),
    (2333,2,[(2,2),(11,1),(53,1)]),
    (1109,2,[(2,2),(277,1)]),
    (10349189,2,[(2,2),(1109,1),(2333,1)]),
    (869331877,2,[(2,2),(3,1),(7,1),(10349189,1)]),
    (3499,2,[(2,1),(3,1),(11,1),(53,1)]),
    (13997,2,[(2,2),(3499,1)]),
    (111977,3,[(2,3),(13997,1)]),
    (83310889,19,[(2,3),(3,1),(31,1),(111977,1)]),
    (171453809563,2,[(2,1),(3,1),(7,3),(83310889,1)]),
    (10657,7,[(2,5),(3,2),(37,1)]),
    (617232127,5,[(2,1),(3,1),(7,2),(197,1),(10657,1)]),
    (25739869,2,[(2,2),(3,1),(7,1),(11,1),(89,1),(313,1)]),
    (6192337,5,[(2,4),(3,1),(23,1),(71,1),(79,1)]),
    (1473776207,5,[(2,1),(7,1),(17,1),(6192337,1)]),
    (16141,6,[(2,2),(3,1),(5,1),(269,1)]),
    (250153219,12,[(2,1),(3,3),(7,1),(41,1),(16141,1)]),
    (32051,10,[(2,1),(5,2),(641,1)]),
    (1277,2,[(2,2),(11,1),(29,1)]),
    (17190233341,6,[(2,2),(3,1),(5,1),(7,1),(1277,1),(32051,1)]),
    (190921,23,[(2,3),(3,1),(5,1),(37,1),(43,1)]),
    (37308254453,2,[(2,2),(7,2),(997,1),(190921,1)]),
    (19993,10,[(2,3),(3,1),(7,2),(17,1)]),
    (1999301,2,[(2,2),(5,2),(19993,1)]),
    (6213827509,10,[(2,2),(3,1),(7,1),(37,1),(1999301,1)]),
    (1439,7,[(2,1),(719,1)]),
    (2897639473,19,[(2,4),(3,1),(7,1),(13,1),(461,1),(1439,1)]),
    (384581,2,[(2,2),(5,1),(7,1),(41,1),(67,1)]),
    (134603351,7,[(2,1),(5,2),(7,1),(384581,1)]),
    (9691441273,5,[(2,3),(3,2),(134603351,1)]),
    (13432337604379,19,[(2,1),(3,2),(7,1),(11,1),(9691441273,1)]),
    (989353,10,[(2,3),(3,2),(7,1),(13,1),(151,1)]),
    (1607,5,[(2,1),(11,1),(73,1)]),
    (231409,7,[(2,4),(3,2),(1607,1)]),
    (9256361,6,[(2,3),(5,1),(231409,1)]),
    (3498904459,2,[(2,1),(3,3),(7,1),(9256361,1)]),
    (283051,10,[(2,1),(3,2),(5,2),(17,1),(37,1)]),
    (79254281,3,[(2,3),(5,1),(7,1),(283051,1)]),
    (1091,2,[(2,1),(5,1),(109,1)]),
    (197034601,17,[(2,3),(3,1),(5,2),(7,1),(43,1),(1091,1)]),
    (4001,3,[(2,5),(5,3)]),
    (392099,2,[(2,1),(7,2),(4001,1)]),
    (3083,2,[(2,1),(23,1),(67,1)]),
    (5171,2,[(2,1),(5,1),(11,1),(47,1)]),
    (941123,5,[(2,1),(7,1),(13,1),(5171,1)]),
    (11605928837,2,[(2,2),(3083,1),(941123,1)]),
    (69635573023,5,[(2,1),(3,1),(11605928837,1)]),
    (2924694066967,3,[(2,1),(3,1),(7,1),(69635573023,1)]),
    (7393,5,[(2,5),(3,1),(7,1),(11,1)]),
    (390823553,3,[(2,7),(7,1),(59,1),(7393,1)]),
    (12583,5,[(2,1),(3,3),(233,1)]),
    (8808101,10,[(2,2),(5,2),(7,1),(12583,1)]),
    (28978652291,2,[(2,1),(5,1),(7,1),(47,1),(8808101,1)]),
    (48871,3,[(2,1),(3,3),(5,1),(181,1)]),
    (3156186923,5,[(2,1),(7,2),(659,1),(48871,1)]),
    (1373,2,[(2,2),(7,3)]),
    (304807,3,[(2,1),(3,1),(37,1),(1373,1)]),
    (1597,11,[(2,2),(3,1),(7,1),(19,1)]),
    (60360320597,3,[(2,2),(31,1),(1597,1),(304807,1)]),
    (18590978743877,2,[(2,2),(7,1),(11,1),(60360320597,1)]),
    (391553,5,[(2,7),(7,1),(19,1),(23,1)]),
    (1193,3,[(2,3),(149,1)]),
    (111456417384859,2,[(2,1),(3,1),(7,1),(13,1),(19,1),(23,1),(1193,1),(391553,1)]),
    (16193,5,[(2,6),(11,1),(23,1)]),
    (182417,3,[(2,4),(13,1),(877,1)]),
    (2122840216912423,6,[(2,1),(3,1),(7,1),(71,1),(241,1),(16193,1),(182417,1)]),
    (106133581,6,[(2,2),(3,2),(5,1),(7,1),(131,1),(643,1)]),
    (4457610403,7,[(2,1),(3,1),(7,1),(106133581,1)])]

private def choices : List ℕ :=
  [
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,35771,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    548591,0,0,0,0,0,1711569511,0,0,0,
    0,0,0,0,0,297809,0,0,0,0,
    0,0,0,0,0,0,0,0,2697487717,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,3298796957,399917037031,0,0,0,0,0,
    0,0,0,0,0,14680513,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    1797293,0,0,2293120586611,0,0,0,0,0,0,
    0,0,0,0,6434353703,0,4363953127297,0,0,0,
    0,0,0,0,0,0,0,0,0,32647320539,
    0,0,13156924369,0,1374214781773,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,1707077051,
    0,26654680037077,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,32695671947,176597,0,0,0,0,0,
    2745737,0,0,0,0,0,0,0,48915049,0,
    3115827637217,0,71361347,0,0,0,0,0,0,0,
    0,0,0,4454215139669,0,0,0,0,0,151285001657791,
    0,0,0,0,0,0,49140444389,0,0,0,
    0,0,30023730976891,0,0,0,0,0,0,0,
    0,8824523,0,0,0,325050960571,0,0,18882750853,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,56684617151,0,
    0,14320741,0,0,0,0,0,100688449,0,0,
    0,83191417,0,0,0,0,0,0,439506229,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,7248695539,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,317189244947,0,148126777,0,0,0,
    63826456219,309079,0,0,0,1740712626676843,0,0,0,0,
    0,0,67670047795463,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,869331877,0,171453809563,0,617232127,0,
    0,0,0,0,25739869,0,0,0,0,1473776207,
    0,250153219,0,0,0,0,0,0,0,0,
    0,0,0,17190233341,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,37308254453,6213827509,
    0,0,0,2897639473,0,0,0,13432337604379,0,0,
    0,0,989353,0,0,0,0,0,3498904459,0,
    0,0,0,0,0,0,79254281,0,0,197034601,
    0,0,0,0,0,0,0,0,0,0,
    392099,2924694066967,0,0,0,0,0,0,0,0,
    390823553,0,0,0,0,28978652291,0,0,0,0,
    0,0,0,0,0,0,0,3156186923,18590978743877,0,
    111456417384859,0,0,0,2122840216912423,0,0,0,0,0,
    0,0,0,0,0,4457610403,0,0,0,0,
    0]

def pass (n q : ℕ) : Bool :=
  if q = 0 then (List.range (n+1)).all fun a => ((a^7+1)%(n+1) != 0) || (a == n)
  else known (cert.map Prod.fst) q && ((n^7+1)%q == 0) && ((n+1)%q != 0) &&
    (List.range 7).all fun i => (List.range (n^3/q+1)).all fun j =>
      let m := ((q-1)*((q-1)*n)^i)%q + q*j
      decide (m ≤ n) || decide (n^3 ≤ m) || ((m^7+1)%(n^7+1) != 0)

def walk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q::qs => pass n q && walk (n+1) qs


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
private theorem certOK : checkPrattList [] cert = true := by decide +kernel
def page (i : ℕ) := walk (i*32+2) ((choices.drop (i*32)).take 32)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block0 : page 0 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block1 : page 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block2 : page 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block3 : page 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block4 : page 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block5 : page 5 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block6 : page 6 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block7 : page 7 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block8 : page 8 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block9 : page 9 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block10 : page 10 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block11 : page 11 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block12 : page 12 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block13 : page 13 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block14 : page 14 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem block15 : page 15 = true := by decide +kernel
private theorem pages (i : ℕ) (hi : i < 16) : page i = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

theorem findPass (a n : ℕ) (qs : List ℕ) (lo : a ≤ n) (hi : n < a+qs.length)
    (ok : walk a qs = true) : ∃ q, pass n q = true := by
  induction qs generalizing a with
  | nil => simp at hi;omega
  | cons q qs ih =>
    rw [walk,Bool.and_eq_true] at ok
    by_cases h : a = n
    · exact ⟨q,h ▸ ok.1⟩
    rw [List.length_cons] at hi
    exact ih _ (by omega) (by omega) ok.2

private theorem len : choices.length = 511 := by decide +kernel

theorem finite : ∀ n : ℕ, 1 < n → n ≤ 512 →
    (∀ a ≤ n, n+1 ∣ a^7+1 → a=n) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ n^7+1 ∧ ¬ q ∣ n+1 ∧
      ∀ i < 7, ∀ j ≤ n^3/q, let m := ((q-1)*((q-1)*n)^i)%q + q*j;
        n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1 := by
  intro n hn le
  let i := (n-2)/32
  have C := pages i (by unfold i;omega)
  unfold page at C
  have low : i*32+2 ≤ n := by unfold i;omega
  have high : n < i*32+2+((choices.drop (i*32)).take 32).length := by
    rw [List.length_take,List.length_drop,len]
    unfold i
    omega
  obtain ⟨q,h⟩ := findPass _ _ _ low high C
  unfold pass at h
  split at h
  · left
    intro a ha div
    have H := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
    simpa [Nat.mod_eq_zero_of_dvd div] using H
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨K,d⟩,nd⟩,T⟩ := h
  have P : ∀ p ∈ cert.map Prod.fst, p.Prime := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact checkPrattList_sound [] cert (by simp) certOK e he
  right
  refine ⟨q,known_sound P K,Nat.dvd_of_mod_eq_zero d,
    fun D => nd (Nat.mod_eq_zero_of_dvd D),?_⟩
  intro u hu j hj
  have H := List.all_eq_true.mp (List.all_eq_true.mp T u (List.mem_range.mpr hu))
    j (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at H
  intro m A B D
  rcases H with ((a|b)|d)
  · exact (not_le.mpr A) a
  · exact (not_le.mpr B) b
  exact d (Nat.mod_eq_zero_of_dvd D)

end SeventhSieve

theorem OMA.solution : OMA.R_oeis_a066023_R1_H2_R2.H2 := SeventhSieve.finite
