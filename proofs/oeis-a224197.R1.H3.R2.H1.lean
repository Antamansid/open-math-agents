import OMAReductions.R_oeis_a224197_R1_H3_R2
import Mathlib

/-! Explicit bounded witnesses for A224197. The check is by the kernel. -/

namespace SunBases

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

private def c3 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(1481,3,[(2,3),(5,1),(37,1)]),
   (2963,2,[(2,1),(1481,1)]),
   (555337,5,[(2,3),(3,4),(857,1)]),
   (1129,11,[(2,3),(3,1),(47,1)]),
   (1871,14,[(2,1),(5,1),(11,1),(17,1)]),
   (80269643,2,[(2,1),(19,1),(1129,1),(1871,1)]),
   (963235717,5,[(2,2),(3,1),(80269643,1)]),
   (11801,3,[(2,3),(5,2),(59,1)]),
   (23603,2,[(2,1),(11801,1)]),
   (47207,5,[(2,1),(23603,1)]),
   (703880162329,19,[(2,3),(3,1),(7,2),(31,1),(409,1),(47207,1)]),
   (893161,21,[(2,3),(3,3),(5,1),(827,1)]),
   (10847,5,[(2,1),(11,1),(17,1),(29,1)]),
   (173378449,11,[(2,4),(3,3),(37,1),(10847,1)]),
   (3716516853294937,5,[(2,3),(3,1),(893161,1),(173378449,1)]),
   (1171,2,[(2,1),(3,2),(5,1),(13,1)]),
   (2618873,3,[(2,3),(23,1),(43,1),(331,1)]),
   (73600806793,10,[(2,3),(3,1),(1171,1),(2618873,1)]),
   (145140790995797,2,[(2,2),(17,1),(29,1),(73600806793,1)]),
   (5929581875342290639,3,[(2,1),(3,1),(11,1),(619,1),(145140790995797,1)]),
   (40722193,5,[(2,4),(3,2),(7,1),(71,1),(569,1)]),
   (22091,2,[(2,1),(5,1),(47,2)]),
   (839459,2,[(2,1),(19,1),(22091,1)]),
   (45330787,5,[(2,1),(3,3),(839459,1)]),
   (17761690285489,7,[(2,4),(3,3),(907,1),(45330787,1)]),
   (159124895558619794622941,3,[(2,2),(5,1),(11,1),(40722193,1),(17761690285489,1)]),
   (3727,3,[(2,1),(3,4),(23,1)]),
   (6037,5,[(2,2),(3,1),(503,1)]),
   (4357861,2,[(2,2),(3,1),(5,1),(13,1),(37,1),(151,1)]),
   (1009,11,[(2,4),(3,2),(7,1)]),
   (1596694069,6,[(2,2),(3,2),(113,1),(389,1),(1009,1)]),
   (862322237873130659320862029,7,[(2,2),(3,4),(17,1),(3727,1),(6037,1),(4357861,1),(1596694069,1)])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem verified3 : checkPrattList [] c3 = true := by decide +kernel

private def c11 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(1427,2,[(2,1),(23,1),(31,1)]),
   (28541,2,[(2,2),(5,1),(1427,1)]),
   (570821,2,[(2,2),(5,1),(28541,1)]),
   (1558803695011,15,[(2,1),(3,1),(5,1),(227,1),(401,1),(570821,1)]),
   (3041,3,[(2,5),(5,1),(19,1)]),
   (2351,13,[(2,1),(5,2),(47,1)]),
   (4703,5,[(2,1),(2351,1)]),
   (56437,2,[(2,2),(3,1),(4703,1)]),
   (225749,2,[(2,2),(56437,1)]),
   (451499,2,[(2,1),(225749,1)]),
   (5417989,2,[(2,2),(3,1),(451499,1)]),
   (32952209099,2,[(2,1),(3041,1),(5417989,1)]),
   (99845193569971,2,[(2,1),(3,1),(5,1),(101,1),(32952209099,1)]),
   (3209588626565413364550948951583,5,[(2,1),(3,1),(7,1),(491,1),(1558803695011,1),(99845193569971,1)]),
   (7541,2,[(2,2),(5,1),(13,1),(29,1)]),
   (467543,5,[(2,1),(31,1),(7541,1)]),
   (1433,3,[(2,3),(179,1)]),
   (4729,17,[(2,3),(3,1),(197,1)]),
   (18917,2,[(2,2),(4729,1)]),
   (264839,7,[(2,1),(7,1),(18917,1)]),
   (9108342889,11,[(2,3),(3,1),(1433,1),(264839,1)]),
   (309683658227,2,[(2,1),(17,1),(9108342889,1)]),
   (6833,3,[(2,4),(7,1),(61,1)]),
   (7457,3,[(2,5),(233,1)]),
   (234167,5,[(2,1),(191,1),(613,1)]),
   (8430013,5,[(2,2),(3,2),(234167,1)]),
   (125725213883,2,[(2,1),(7457,1),(8430013,1)]),
   (183843202702983347,2,[(2,1),(107,1),(6833,1),(125725213883,1)]),
   (159712414501576648445441440982853403,2,[(2,1),(3,1),(467543,1),(309683658227,1),(183843202702983347,1)]),
   (4507,2,[(2,1),(3,1),(751,1)]),
   (72953,3,[(2,3),(11,1),(829,1)]),
   (1619,2,[(2,1),(809,1)]),
   (5477,2,[(2,2),(37,2)]),
   (10453,5,[(2,2),(3,1),(13,1),(67,1)]),
   (3191,11,[(2,1),(5,1),(11,1),(29,1)]),
   (343601,3,[(2,4),(5,2),(859,1)]),
   (1803905251,2,[(2,1),(3,1),(5,3),(7,1),(343601,1)]),
   (3660982413178477,2,[(2,2),(3,1),(53,1),(3191,1),(1803905251,1)]),
   (175096669025914427650827084349,6,[(2,2),(3,1),(43,1),(1619,1),(5477,1),(10453,1),(3660982413178477,1)]),
   (2878581981029102066426571139914913733951,11,[(2,1),(5,2),(4507,1),(72953,1),(175096669025914427650827084349,1)]),
   (14939,2,[(2,1),(7,1),(11,1),(97,1)]),
   (5279,7,[(2,1),(7,1),(13,1),(29,1)]),
   (10559,23,[(2,1),(5279,1)]),
   (971429,2,[(2,2),(23,1),(10559,1)]),
   (683886017,3,[(2,6),(11,1),(971429,1)]),
   (4103316103,3,[(2,1),(3,1),(683886017,1)]),
   (24251,6,[(2,1),(5,3),(97,1)]),
   (36151,3,[(2,1),(3,1),(5,2),(241,1)]),
   (361511,13,[(2,1),(5,1),(36151,1)]),
   (15183463,5,[(2,1),(3,1),(7,1),(361511,1)]),
   (60733853,2,[(2,2),(15183463,1)]),
   (115151385289,14,[(2,3),(3,1),(79,1),(60733853,1)]),
   (7801234838108679837479,11,[(2,1),(7,1),(383,1),(521,1),(24251,1),(115151385289,1)]),
   (14466380630989407031098653717910377041,13,[(2,4),(3,1),(5,1),(7,1),(269,1),(4103316103,1),(7801234838108679837479,1)]),
   (18153513860693463137556954182916502299701917,2,[(2,2),(3,1),(7,1),(14939,1),(14466380630989407031098653717910377041,1)]),
   (176597,2,[(2,2),(7,2),(17,1),(53,1)]),
   (3457,7,[(2,7),(3,3)]),
   (8443,2,[(2,1),(3,2),(7,1),(67,1)]),
   (33773,2,[(2,2),(8443,1)]),
   (18447015239,7,[(2,1),(79,1),(3457,1),(33773,1)]),
   (5689,11,[(2,3),(3,2),(79,1)]),
   (90803,2,[(2,1),(83,1),(547,1)]),
   (181607,5,[(2,1),(90803,1)]),
   (39227113,5,[(2,3),(3,3),(181607,1)]),
   (1163,5,[(2,1),(7,1),(83,1)]),
   (4567,3,[(2,1),(3,1),(761,1)]),
   (25123021331,2,[(2,1),(5,1),(11,1),(43,1),(1163,1),(4567,1)]),
   (10730898346036038924226639,3,[(2,1),(3,1),(11,1),(29,1),(5689,1),(39227113,1),(25123021331,1)]),
   (324634500449661848643847548156597257384860947407,5,[(2,1),(7,1),(29,1),(89,1),(257,1),(176597,1),(18447015239,1),(10730898346036038924226639,1)])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem verified11 : checkPrattList [] c11 = true := by decide +kernel

private def c16 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(1499,2,[(2,1),(7,1),(107,1)]),
   (1049,3,[(2,3),(131,1)]),
   (2099,2,[(2,1),(1049,1)]),
   (269010992699,2,[(2,1),(7,1),(31,1),(197,1),(1499,1),(2099,1)]),
   (4969,11,[(2,3),(3,3),(23,1)]),
   (6949,2,[(2,2),(3,2),(193,1)]),
   (2183236347469,13,[(2,2),(3,1),(11,1),(479,1),(4969,1),(6949,1)]),
   (8732945389877,2,[(2,2),(2183236347469,1)]),
   (6037,5,[(2,2),(3,1),(503,1)]),
   (18899,2,[(2,1),(11,1),(859,1)]),
   (37799,11,[(2,1),(18899,1)]),
   (7001,3,[(2,3),(5,3),(7,1)]),
   (1764253,5,[(2,2),(3,2),(7,1),(7001,1)]),
   (13242483019,3,[(2,1),(3,3),(139,1),(1764253,1)]),
   (24174689124716701577,3,[(2,3),(6037,1),(37799,1),(13242483019,1)]),
   (2160742626152272302164117032693944938593,5,[(2,5),(3,1),(13,1),(59,1),(139,1),(8732945389877,1),(24174689124716701577,1)]),
   (27900648903756816515507098031126993576512777263960337,15,[(2,4),(3,1),(269010992699,1),(2160742626152272302164117032693944938593,1)]),
   (2221,2,[(2,2),(3,1),(5,1),(37,1)]),
   (1289,6,[(2,3),(7,1),(23,1)]),
   (10313,3,[(2,3),(1289,1)]),
   (1237,2,[(2,2),(3,1),(103,1)]),
   (59377,5,[(2,4),(3,1),(1237,1)]),
   (67537,5,[(2,4),(3,2),(7,1),(67,1)]),
   (2377,5,[(2,3),(3,3),(11,1)]),
   (3908027,2,[(2,1),(61,1),(103,1),(311,1)]),
   (403159,6,[(2,1),(3,1),(7,1),(29,1),(331,1)]),
   (103724747521,11,[(2,8),(3,1),(5,1),(67,1),(403159,1)]),
   (44483,2,[(2,1),(23,1),(967,1)]),
   (305021,2,[(2,2),(5,1),(101,1),(151,1)]),
   (542729965721,3,[(2,3),(5,1),(44483,1),(305021,1)]),
   (1076213151730588792232622235697486863,6,[(2,1),(3,1),(7,3),(2377,1),(3908027,1),(103724747521,1),(542729965721,1)]),
   (1992885813590401650489878957530315850400416582577420740161,26,[(2,6),(3,2),(5,1),(7,1),(2221,1),(10313,1),(59377,1),(67537,1),(1076213151730588792232622235697486863,1)]),
   (29833,5,[(2,3),(3,1),(11,1),(113,1)]),
   (86038373,2,[(2,2),(7,1),(103,1),(29833,1)]),
   (2933717,2,[(2,2),(31,1),(59,1),(401,1)]),
   (33797,3,[(2,2),(7,1),(17,1),(71,1)]),
   (50560313,3,[(2,3),(11,1),(17,1),(33797,1)]),
   (2969,3,[(2,3),(7,1),(53,1)]),
   (178141,2,[(2,2),(3,1),(5,1),(2969,1)]),
   (17107949077,2,[(2,2),(3,1),(53,1),(151,1),(178141,1)]),
   (693487,3,[(2,1),(3,2),(59,1),(653,1)]),
   (8581,6,[(2,2),(3,1),(5,1),(11,1),(13,1)]),
   (325993,10,[(2,3),(3,1),(17,2),(47,1)]),
   (27973459331,2,[(2,1),(5,1),(8581,1),(325993,1)]),
   (7837289077995187589,2,[(2,2),(101,1),(693487,1),(27973459331,1)]),
   (635258138410160527111163757786573141763213,5,[(2,2),(3,2),(19,1),(137,1),(50560313,1),(17107949077,1),(7837289077995187589,1)]),
   (15621261823554063316965779174311714445007628139707423,5,[(2,1),(3,1),(11,1),(127,1),(2933717,1),(635258138410160527111163757786573141763213,1)]),
   (26880559030112093706614378736701266113781085954588867418855581,2,[(2,2),(5,1),(86038373,1),(15621261823554063316965779174311714445007628139707423,1)])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem verified16 : checkPrattList [] c16 = true := by decide +kernel

private def c19 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(1487,5,[(2,1),(743,1)]),
   (8923,2,[(2,1),(3,1),(1487,1)]),
   (2939,2,[(2,1),(13,1),(113,1)]),
   (8411419,2,[(2,1),(3,3),(53,1),(2939,1)]),
   (63337,5,[(2,3),(3,1),(7,1),(13,1),(29,1)]),
   (1559,19,[(2,1),(19,1),(41,1)]),
   (3119,7,[(2,1),(1559,1)]),
   (38821,2,[(2,2),(3,1),(5,1),(647,1)]),
   (5827,2,[(2,1),(3,1),(971,1)]),
   (58271,11,[(2,1),(5,1),(5827,1)]),
   (64447727,5,[(2,1),(7,1),(79,1),(58271,1)]),
   (1453,2,[(2,2),(3,1),(11,2)]),
   (98862121,13,[(2,3),(3,5),(5,1),(7,1),(1453,1)]),
   (79751069,2,[(2,2),(41,1),(43,2),(263,1)]),
   (54306721873152239,7,[(2,1),(7,2),(43,1),(283,1),(571,1),(79751069,1)]),
   (181996495909204800258808062943454045011095529,14,[(2,3),(3,1),(181,1),(3119,1),(38821,1),(64447727,1),(98862121,1),(54306721873152239,1)]),
   (30961822996923903709702851195196688208058796699453279,11,[(2,1),(17,1),(79,1),(63337,1),(181996495909204800258808062943454045011095529,1)]),
   (5451734423778852155641810358191112898845074196557282687070208891559,3,[(2,1),(3,1),(17,1),(23,1),(8923,1),(8411419,1),(30961822996923903709702851195196688208058796699453279,1)]),
   (1361,3,[(2,4),(5,1),(17,1)]),
   (3499,2,[(2,1),(3,1),(11,1),(53,1)]),
   (334090513,5,[(2,4),(3,2),(7,1),(431,1),(769,1)]),
   (794207,5,[(2,1),(7,1),(17,1),(47,1),(71,1)]),
   (29009,3,[(2,4),(7,2),(37,1)]),
   (462639709297,11,[(2,4),(3,3),(19,1),(29,1),(67,1),(29009,1)]),
   (1850558837189,2,[(2,2),(462639709297,1)]),
   (472019,6,[(2,1),(53,1),(61,1),(73,1)]),
   (4967089922369,3,[(2,6),(7,1),(83,1),(283,1),(472019,1)]),
   (1250097332529523261144580777,3,[(2,3),(17,1),(1850558837189,1),(4967089922369,1)]),
   (32946315198815585547465426377835001,26,[(2,3),(3,1),(5,4),(7,1),(251,1),(1250097332529523261144580777,1)]),
   (8320849741323622060784887896149062439267827,2,[(2,1),(3,1),(53,1),(794207,1),(32946315198815585547465426377835001,1)]),
   (6989513782711842531059305832765212448984974681,11,[(2,3),(3,1),(5,1),(7,1),(8320849741323622060784887896149062439267827,1)]),
   (982737863721426763297708994290413207546612357585661602928122797059,2,[(2,1),(3,1),(11,1),(13,1),(103,1),(1361,1),(3499,1),(334090513,1),(6989513782711842531059305832765212448984974681,1)]),
   (265449289845522025887870771865772092316830557132178226890121104959200609,3,[(2,5),(23,1),(367,1),(982737863721426763297708994290413207546612357585661602928122797059,1)])]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem verified19 : checkPrattList [] c19 = true := by decide +kernel

open OMA.S_oeis_a224197
private def P (n : ℕ) : ℕ := [0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79][n]?.getD 0

private def B (n : ℕ) : ℕ := [0,0,11,26,51,124,177,312,394,668,843,978,1398,1730,1911,2242,2859,3496,3785,4722,5339][n]?.getD 0

private def V (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => V b n * b + P (n+1)^2

private theorem next (b n : ℕ) : val (n+1) b = val n b * b + p (n+1)^2 := by
  unfold val
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_mul]
  simp only [Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_Icc.mp hi).2
  rw [show n+1-i = n-i+1 by omega, pow_succ b, mul_assoc]

set_option maxHeartbeats 3000000 in
private theorem P_eq (n : ℕ) (h : 1 ≤ n) (k : n ≤ 22) : p n = P n := by
  have test : ∀ i : Fin 22, Nat.Prime (P (i.val+1)) ∧
      Nat.count Nat.Prime (P (i.val+1)) = i.val := by decide +kernel
  obtain ⟨hp,he⟩ := test ⟨n-1, by omega⟩
  simp only [Nat.sub_add_cancel h] at hp he
  unfold p
  rw [← he]
  exact Nat.nth_count hp

private theorem V_eq (n b : ℕ) (k : n ≤ 20) : val n b = V b n := by
  induction n with
  | zero => simp [val, V]
  | succ n ih =>
    rw [next, ih (by omega), P_eq _ (by omega) (by omega), V]
private theorem listed {l : List (ℕ × ℕ × List (ℕ × ℕ))} (h : checkPrattList [] l = true)
    (v : ℕ) (hv : (l.map Prod.fst).contains v = true) : v.Prime := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hv)
  exact checkPrattList_sound [] l (by simp) h _ he

private def certified (v : ℕ) :=
  decide (v < 1000) && trialPrime v || (c3.map Prod.fst).contains v ||
    (c11.map Prod.fst).contains v || (c16.map Prod.fst).contains v ||
    (c19.map Prod.fst).contains v

private theorem correct (v : ℕ) (h : certified v = true) : v.Prime := by
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((⟨_,h⟩|h)|h)|h)|h
  · exact trialPrime_sound h
  · exact listed verified3 _ h
  · exact listed verified11 _ h
  · exact listed verified16 _ h
  · exact listed verified19 _ h

set_option maxHeartbeats 2000000 in
private theorem table : ∀ i : Fin 19, let n := i.val+2
    P n ^ 2 < B n ∧ B n < P (n+1)*P (n+2) ∧ certified (V (B n) n) = true := by
  decide +kernel

theorem upperWitness (n : ℕ) (h : 2 ≤ n) (k : n ≤ 20) :
    p n ^ 2 < B n ∧ B n < p (n+1)*p (n+2) ∧ (val n (B n)).Prime := by
  have ht := table ⟨n-2, by omega⟩
  simp only [Nat.sub_add_cancel h] at ht
  rw [P_eq n (by omega) (by omega),P_eq (n+1) (by omega) (by omega),
    P_eq (n+2) (by omega) (by omega),V_eq n _ k]
  exact ⟨ht.1,ht.2.1,correct _ ht.2.2⟩

private def lower (n : ℕ) : ℕ :=
  [0,0,11,26,51,124,177,312,394,668,843,978,1398,1730,1911,2242,2859,3496,3724,4532,5073][n]?.getD 0

private def eliminates (v : ℕ) : Bool :=
  decide (2 < v) && decide (powMod 2 (v-1) v ≠ 1)

private theorem eliminates_sound {v : ℕ} (h : eliminates v = true) : ¬ v.Prime := by
  simp only [eliminates,Bool.and_eq_true,decide_eq_true_eq,powMod_eq] at h
  intro hp
  have hco : Nat.Coprime 2 v := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h.1)).symm
  have he := Nat.ModEq.pow_card_sub_one_eq_one hp hco
  exact h.2 (Eq.trans he (Nat.mod_eq_of_lt (by omega : 1 < v)))
private def cleared (n : ℕ) : Bool :=
  (List.range (lower n - (P n ^ 2 + 1))).all fun i => eliminates (V (P n ^ 2 + 1 + i) n)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ i : Fin 19, cleared (i.val+2) = true := by
  decide +kernel

theorem witness_bounds (n : ℕ) (hn : 2 ≤ n) (hk : n ≤ 20) :
    lower n ≤ a n ∧ a n ≤ B n ∧ B n < p (n+1)*p (n+2) := by
  obtain ⟨hl,hu,hp⟩ := upperWitness n hn hk
  let S := {b : ℕ | p n ^ 2 < b ∧ (val n b).Prime}
  have hw : B n ∈ S := ⟨hl,hp⟩
  refine ⟨?_,Nat.sInf_le hw,hu⟩
  have ha : a n ∈ S := Nat.sInf_mem (Set.nonempty_of_mem hw)
  obtain ⟨ha',hap⟩ := ha
  by_contra! hlt
  rw [P_eq n (by omega) (by omega)] at ha'
  have test := checked ⟨n-2,by omega⟩
  simp only [Nat.sub_add_cancel hn,cleared,List.all_eq_true] at test
  have hbad := test (a n - (P n^2+1)) (List.mem_range.mpr (by omega))
  rw [show P n^2 + 1 + (a n - (P n^2+1)) = a n by omega, ← V_eq _ _ hk] at hbad
  exact eliminates_sound hbad hap

theorem exact_prefix (n : ℕ) (hn : 2 ≤ n) (hk : n ≤ 17) :
    a n = B n := by
  have test : ∀ i : Fin 16, lower (i.val+2) = B (i.val+2) := by decide
  have he := test ⟨n-2,by omega⟩
  simp only [Nat.sub_add_cancel hn] at he
  have hw := witness_bounds n hn (by omega)
  exact le_antisymm hw.2.1 (he ▸ hw.1)

theorem initial (n : ℕ) (hn : 2 ≤ n) (hk : n ≤ 20) :
    a n < p (n+1)*p (n+2) := by
  have hw := witness_bounds n hn hk
  exact lt_of_le_of_lt hw.2.1 hw.2.2

end SunBases

theorem OMA.solution : OMA.R_oeis_a224197_R1_H3_R2.H1 := by
  intro n hn hk
  exact ⟨SunBases.B n,SunBases.upperWitness n hn hk⟩
