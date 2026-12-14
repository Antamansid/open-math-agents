import OMAReductions.R_oeis_a003459_R1_H2_R1
import Mathlib
/-!
Decimal absolute primes with one exceptional digit.
The obstruction follows A. Slinko, Absolute Primes, Lemma 6, arXiv:1811.08613.
The finite length bootstrap extends the approach in @semyonfox desk note 1135083.
All prime tests, power residues and least common multiples are checked by the kernel.
-/

namespace Permute
open Finset

def value (k a b j : ℕ) :=
  Nat.ofDigits (α := ℕ) 10 (List.replicate j a ++ b :: List.replicate (k-j) a)

def valid (k a b : ℕ) :=
  ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cace4566ad74f14f3cb7304d48079e12b5e7c0f3/reductions/oeis-a003459.R1.H2.R1.lean
lemma at_pos {k a b j : ℕ} (h : valid k a b) (hj : j ≤ k) : (value k a b j).Prime := by
  apply h
  have he : j+(k-j)=k := by omega
  conv_rhs => rw [← he,List.replicate_add]
  exact List.perm_middle

lemma rep (k a : ℕ) :
    9*Nat.ofDigits (α := ℕ) 10 (List.replicate k a)+a = a*10^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ]; linarith

lemma identity {k j : ℕ} (a b : ℕ) (hj : j ≤ k) :
    9*value k a b j + a + 9*a*10^j = a*10^(k+1)+9*b*10^j := by
  unfold value
  rw [Nat.ofDigits_append,List.length_replicate,Nat.ofDigits_cons,pow_succ,
    show 10^k = 10^j*10^(k-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
  linarith only [rep j a,congrArg (· * 10^j) (rep (k-j) a)]

lemma large {k j a b : ℕ} (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hj : j ≤ k) :
    10^k ≤ value k a b j := by
  have h := identity a b hj
  rw [pow_succ] at h
  have ha1 : 1 ≤ a := by simp at ha; omega
  have hb1 : 1 ≤ b := by simp at hb; omega
  have hj1 : 1 ≤ 10^j := Nat.one_le_pow _ _ (by decide)
  have hk := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  nlinarith [Nat.mul_le_mul_right (10^j) hb1,
    Nat.mul_le_mul_left (a-1) hk, Nat.mul_le_mul_left (a-1) hj1,
    Nat.sub_add_cancel ha1]

lemma orbit (q : ℕ) (hq : q.Prime) (h : IsPrimitiveRoot (10 : ZMod q) (q-1))
    (x : ZMod q) (hx : x ≠ 0) : ∃ j < q-1, (10 : ZMod q)^j=x := by
  let _ : Fact q.Prime := ⟨hq⟩
  let f : ℕ → ZMod q := fun i => 10^i
  have hi : Set.InjOn f (↑(range (q-1)) : Set ℕ) :=
    fun _ hu _ hv he => h.pow_inj (mem_range.mp hu) (mem_range.mp hv) he
  have hn : (10 : ZMod q) ≠ 0 := (h.isUnit (by have := hq.two_le; omega)).ne_zero
  have he : (range (q-1)).image f = univ.erase 0 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨pow_ne_zero i hn,mem_univ _⟩
    rw [card_image_of_injOn hi,card_range,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have hx' : x ∈ (range (q-1)).image f := he.symm ▸ (mem_erase.mpr ⟨hx,mem_univ _⟩)
  obtain ⟨i,h1,h2⟩ := mem_image.mp hx'
  exact ⟨i,mem_range.mp h1,h2⟩

theorem slinko {k a b : ℕ} (hk : 3 ≤ k)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ))
    (hne : a ≠ b) (hp : valid k a b) (q : ℕ) (hq : q.Prime) (hq11 : 11 ≤ q)
    (hl : q-1 ≤ k+1) (hr : IsPrimitiveRoot (10 : ZMod q) (q-1)) : q-1 ∣ k+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_contra hn
  have hay : 1 ≤ a ∧ a ≤ 9 := by simp at ha; omega
  have hby : 1 ≤ b ∧ b ≤ 9 := by simp at hb; omega
  have haz : (a : ZMod q) ≠ 0 := fun h =>
    (by omega : a < q).not_ge (Nat.le_of_dvd hay.1 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h9 : (9 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 9 := fun h => (by omega : 9 < q).not_ge (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 9 q).mp h
  have hab : (a : ZMod q) ≠ (b : ZMod q) := fun h =>
    hne (((ZMod.natCast_eq_natCast_iff a b q).mp h).eq_of_lt_of_lt (by omega) (by omega))
  have hpow : (10 : ZMod q)^(k+1) ≠ 1 := fun h => hn (hr.dvd_of_pow_eq_one _ h)
  let X : ZMod q := a*((10:ZMod q)^(k+1)-1)
  let Y : ZMod q := 9*((a:ZMod q)-b)
  have hx : X ≠ 0 := mul_ne_zero haz (sub_ne_zero.mpr hpow)
  have hy : Y ≠ 0 := mul_ne_zero h9 (sub_ne_zero.mpr hab)
  obtain ⟨j,hj,hj'⟩ := orbit q hq hr (X/Y) (div_ne_zero hx hy)
  have hjk : j ≤ k := by omega
  have he := congrArg (fun t : ℕ => (t : ZMod q)) (identity a b hjk)
  push_cast at he
  have eq := (eq_div_iff hy).mp hj'
  unfold X Y at eq
  have hz : (9 : ZMod q) * (value k a b j : ZMod q) = 0 := by
    linear_combination he - eq
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left h9)
  have hqv := ((at_pos hp hjk).dvd_iff_eq hq.ne_one).mp hd
  have bound (i : ℕ) (hi : 3 ≤ i) : i+2 < 10^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have := (bound k hk).trans_le (large ha hb hjk)
  omega

end Permute


namespace Permute
def smallCheck (k a b : ℕ) : Bool :=
  (List.range (k+1)).any fun j =>
    [3,7,11,13,17,19,23,29,31,43,47,131].any fun d =>
      decide (1 < d ∧ d < value k a b j ∧ value k a b j % d = 0)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkSmall : ∀ i : Fin 13, ∀ a b : Fin 10, a.val ∈ ([1,3,7,9] : List ℕ) →
    b.val ∈ ([1,3,7,9] : List ℕ) → a.val ≠ b.val →
    smallCheck (i.val+3) a.val b.val = true := by decide +kernel

theorem start {k a b : ℕ} (hk : 3 ≤ k)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ))
    (hne : a ≠ b) (hp : valid k a b) : 17 ≤ k+1 := by
  by_contra! h
  have hh := checkSmall ⟨k-3,by omega⟩ ⟨a,by simp at ha; omega⟩ ⟨b,by simp at hb; omega⟩ ha hb hne
  change smallCheck (k-3+3) a b = true at hh
  rw [Nat.sub_add_cancel hk] at hh
  obtain ⟨j,hj,H⟩ := List.any_eq_true.mp hh
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp H
  obtain ⟨hd1,hl,hm⟩ := of_decide_eq_true hd
  have hpj := at_pos hp (Nat.le_of_lt_succ (List.mem_range.mp hj))
  exact hl.ne ((hpj.dvd_iff_eq hd1.ne').mp (Nat.dvd_of_mod_eq_zero hm)).symm

end Permute


namespace Permute
abbrev Row := ℕ × List ℕ

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p+1)).all
    (fun d => decide (2 ≤ d → p%d ≠ 0))

def check (cap : ℕ) (u : Row) : Bool :=
  let q := u.1
  decide (11 ≤ q ∧ q-1 ≤ cap ∧ u.2.prod = q-1 ∧ 10^(q-1)%q = 1) &&
    trial q && (u.2.all fun p => trial p && decide (10^((q-1)/p)%q ≠ 1))

def modulus : List Row → ℕ
  | [] => 1
  | u::us => Nat.lcm (u.1-1) (modulus us)

def checked (cap bound : ℕ) (L : List Row) : Bool :=
  L.all (check cap) && decide (bound ≤ modulus L)


lemma trial_ok {p : ℕ} (h : trial p = true) : p.Prime := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hl,?_⟩
  intro d hd hu hdiv
  have he := List.all_eq_true.mp hh d (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  exact of_decide_eq_true he hd (Nat.mod_eq_zero_of_dvd hdiv)

lemma in_factors (L : List ℕ) (hl : ∀ p ∈ L, Nat.Prime p)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ L.prod) : r ∈ L := by
  induction L with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (hl p (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun q hq => hl q (by simp [hq])) h))

lemma check_ok {cap q : ℕ} {L : List ℕ} (h : check cap (q,L) = true) :
    q.Prime ∧ 11 ≤ q ∧ q-1 ≤ cap ∧ IsPrimitiveRoot (10 : ZMod q) (q-1) := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2,h3⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h11,hcap,he,hpow⟩ := of_decide_eq_true h2
  change 11 ≤ q at h11
  change L.prod=q-1 at he
  have cast (i : ℕ) : (10 : ZMod q)^i = 1 ↔ 10^i%q=1 := by
    have H := ZMod.natCast_eq_natCast_iff (10^i) 1 q
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < q)] at H
    push_cast at H
    exact H
  refine ⟨trial_ok h3,h11,hcap,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) ((cast _).mpr hpow)
  intro r hr hd
  have hf (p : ℕ) (hp : p ∈ L) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp)
  have ht := in_factors L (fun p hp => trial_ok (hf p hp).1) r hr (he.symm ▸ hd)
  exact fun h => of_decide_eq_true (hf r ht).2 ((cast _).mp h)

def restrict (n : ℕ) :=
  ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ n → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ n

theorem advance {cap bound n : ℕ} (L : List Row) (hn : 0 < n) (hr : restrict n)
    (hc : cap ≤ n) (ht : checked cap bound L = true) : bound ≤ n := by
  obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp ht
  apply (of_decide_eq_true hB).trans
  apply Nat.le_of_dvd hn
  clear hB ht
  induction L with
  | nil => exact one_dvd _
  | cons u us ih =>
    obtain ⟨q,fs⟩ := u
    rw [modulus]
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hA
    obtain ⟨h3,h4,h5,h6⟩ := check_ok h1
    exact Nat.lcm_dvd (hr q h3 h4 (h5.trans hc) h6) (ih h2)

end Permute


namespace Permute
lemma raiseLength {n : ℕ} (hn : 17 ≤ n) (hr : restrict n) : 50000 ≤ n := by
  have hn0 : 0 < n := by omega
  have h16 : 16 ∣ n := by
    have hc : check 17 (17,[2,2,2,2]) = true := by decide +kernel
    obtain ⟨hp,hq,hl,ho⟩ := check_ok hc
    exact hr 17 hp hq (hl.trans hn) ho
  have h32 : 32 ≤ n := by omega
  have h2772 := advance (bound := 2772) [(19,[2, 3, 3]),
  (23,[2, 11]),
  (29,[2, 2, 7])]
    hn0 hr h32 (by decide +kernel)
  exact advance [(47,[2, 23]),
  (59,[2, 29]),
  (61,[2, 2, 3, 5]),
  (97,[2, 2, 2, 2, 2, 3]),
  (167,[2, 83]),
  (179,[2, 89]),
  (263,[2, 131]),
  (383,[2, 191]),
  (503,[2, 251]),
  (863,[2, 431]),
  (887,[2, 443]),
  (983,[2, 491])]
    hn0 hr h2772 (by decide +kernel)

end Permute


namespace Permute
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16384 in
theorem huge {n : ℕ} (hn : 17 ≤ n) (hr : restrict n) : 10^1082 < n := by
  have hcap : 50000 ≤ n := raiseLength hn hr
  have hn0 : 0 < n := by omega
  exact advance (bound := 10^1082+1) [(49993,[2, 2, 2, 3, 2083]),
  (49943,[2, 24971]),
  (49937,[2, 2, 2, 2, 3121]),
  (49927,[2, 3, 53, 157]),
  (49891,[2, 3, 5, 1663]),
  (49823,[2, 29, 859]),
  (49807,[2, 3, 3, 2767]),
  (49783,[2, 3, 8297]),
  (49739,[2, 13, 1913]),
  (49727,[2, 23, 23, 47]),
  (49697,[2, 2, 2, 2, 2, 1553]),
  (49549,[2, 2, 3, 4129]),
  (49499,[2, 24749]),
  (49463,[2, 7, 3533]),
  (49433,[2, 2, 2, 37, 167]),
  (49429,[2, 2, 3, 3, 1373]),
  (49367,[2, 24683]),
  (49331,[2, 5, 4933]),
  (49261,[2, 2, 3, 5, 821]),
  (49223,[2, 24611]),
  (49207,[2, 3, 59, 139]),
  (49139,[2, 79, 311]),
  (49109,[2, 2, 12277]),
  (49103,[2, 24551]),
  (49033,[2, 2, 2, 3, 3, 3, 227]),
  (49019,[2, 24509]),
  (48869,[2, 2, 19, 643]),
  (48859,[2, 3, 17, 479]),
  (48857,[2, 2, 2, 31, 197]),
  (48847,[2, 3, 7, 1163]),
  (48821,[2, 2, 5, 2441]),
  (48779,[2, 29, 29, 29]),
  (48767,[2, 37, 659]),
  (48647,[2, 13, 1871]),
  (48611,[2, 5, 4861]),
  (48593,[2, 2, 2, 2, 3037]),
  (48589,[2, 2, 3, 4049]),
  (48539,[2, 7, 3467]),
  (48527,[2, 19, 1277]),
  (48407,[2, 24203]),
  (48383,[2, 17, 1423]),
  (48371,[2, 5, 7, 691]),
  (48353,[2, 2, 2, 2, 2, 1511]),
  (48341,[2, 2, 5, 2417]),
  (48221,[2, 2, 5, 2411]),
  (48131,[2, 5, 4813]),
  (48029,[2, 2, 12007]),
  (48023,[2, 13, 1847]),
  (48017,[2, 2, 2, 2, 3001]),
  (47977,[2, 2, 2, 3, 1999]),
  (47939,[2, 11, 2179]),
  (47903,[2, 43, 557]),
  (47869,[2, 2, 3, 3989]),
  (47857,[2, 2, 2, 2, 3, 997]),
  (47819,[2, 23909]),
  (47779,[2, 3, 7963]),
  (47777,[2, 2, 2, 2, 2, 1493]),
  (47543,[2, 11, 2161]),
  (47513,[2, 2, 2, 5939]),
  (47497,[2, 2, 2, 3, 1979]),
  (47459,[2, 61, 389]),
  (47417,[2, 2, 2, 5927]),
  (47407,[2, 3, 7901]),
  (47339,[2, 23669]),
  (47309,[2, 2, 11827]),
  (47303,[2, 67, 353]),
  (47297,[2, 2, 2, 2, 2, 2, 739]),
  (47207,[2, 23603]),
  (47149,[2, 2, 3, 3929]),
  (47143,[2, 3, 3, 3, 3, 3, 97]),
  (47087,[2, 13, 1811]),
  (47051,[2, 5, 5, 941]),
  (47017,[2, 2, 2, 3, 3, 653]),
  (46829,[2, 2, 23, 509]),
  (46771,[2, 3, 5, 1559]),
  (46703,[2, 19, 1229]),
  (46589,[2, 2, 19, 613]),
  (46457,[2, 2, 2, 5807]),
  (46451,[2, 5, 5, 929]),
  (46349,[2, 2, 11587]),
  (46337,[2, 2, 2, 2, 2, 2, 2, 2, 181]),
  (46327,[2, 3, 7, 1103]),
  (46219,[2, 3, 7703]),
  (46181,[2, 2, 5, 2309]),
  (46141,[2, 2, 3, 5, 769]),
  (45989,[2, 2, 11497]),
  (45971,[2, 5, 4597]),
  (45949,[2, 2, 3, 7, 547]),
  (45887,[2, 22943]),
  (45869,[2, 2, 11467]),
  (45823,[2, 3, 7, 1091]),
  (45737,[2, 2, 2, 5717]),
  (45691,[2, 3, 5, 1523]),
  (45659,[2, 37, 617]),
  (45503,[2, 22751]),
  (45491,[2, 5, 4549]),
  (45433,[2, 2, 2, 3, 3, 631]),
  (45389,[2, 2, 7, 1621]),
  (45377,[2, 2, 2, 2, 2, 2, 709]),
  (45341,[2, 2, 5, 2267]),
  (45337,[2, 2, 2, 3, 1889]),
  (45247,[2, 3, 7541]),
  (45179,[2, 7, 7, 461]),
  (45061,[2, 2, 3, 5, 751]),
  (45007,[2, 3, 13, 577]),
  (44971,[2, 3, 5, 1499]),
  (44953,[2, 2, 2, 3, 1873]),
  (44939,[2, 22469]),
  (44927,[2, 7, 3209]),
  (44909,[2, 2, 103, 109]),
  (44819,[2, 22409]),
  (44789,[2, 2, 11197]),
  (44753,[2, 2, 2, 2, 2797]),
  (44741,[2, 2, 5, 2237]),
  (44699,[2, 22349]),
  (44687,[2, 22343]),
  (44657,[2, 2, 2, 2, 2791]),
  (44647,[2, 3, 7, 1063]),
  (44579,[2, 31, 719]),
  (44543,[2, 22271]),
  (44383,[2, 3, 13, 569]),
  (44263,[2, 3, 3, 2459]),
  (44189,[2, 2, 11047]),
  (44131,[2, 3, 5, 1471]),
  (44059,[2, 3, 7, 1049]),
  (44029,[2, 2, 3, 3, 1223]),
  (43943,[2, 127, 173]),
  (43783,[2, 3, 7297]),
  (43669,[2, 2, 3, 3, 1213]),
  (43607,[2, 21803]),
  (43487,[2, 17, 1279]),
  (43411,[2, 3, 5, 1447]),
  (43331,[2, 5, 7, 619]),
  (43313,[2, 2, 2, 2, 2707]),
  (43223,[2, 21611]),
  (43103,[2, 23, 937]),
  (43063,[2, 3, 7177]),
  (42989,[2, 2, 11, 977]),
  (42937,[2, 2, 2, 3, 1789]),
  (42859,[2, 3, 3, 2381]),
  (42767,[2, 21383]),
  (42737,[2, 2, 2, 2, 2671]),
  (42709,[2, 2, 3, 3559]),
  (42697,[2, 2, 2, 3, 3, 593]),
  (42577,[2, 2, 2, 2, 3, 887]),
  (42509,[2, 2, 10627]),
  (42499,[2, 3, 3, 3, 787]),
  (42473,[2, 2, 2, 5309]),
  (42349,[2, 2, 3, 3529]),
  (42299,[2, 21149]),
  (42221,[2, 2, 5, 2111]),
  (42179,[2, 21089]),
  (42139,[2, 3, 3, 2341]),
  (42061,[2, 2, 3, 5, 701]),
  (42023,[2, 21011]),
  (41983,[2, 3, 6997]),
  (41981,[2, 2, 5, 2099]),
  (41927,[2, 20963]),
  (41903,[2, 7, 41, 73]),
  (41897,[2, 2, 2, 5237]),
  (41687,[2, 19, 1097]),
  (41669,[2, 2, 11, 947]),
  (41621,[2, 2, 5, 2081]),
  (41579,[2, 20789]),
  (41543,[2, 20771]),
  (41513,[2, 2, 2, 5189]),
  (41389,[2, 2, 3, 3449]),
  (41381,[2, 2, 5, 2069]),
  (41299,[2, 3, 6883]),
  (41179,[2, 3, 6863]),
  (41177,[2, 2, 2, 5147]),
  (41113,[2, 2, 2, 3, 3, 571]),
  (41057,[2, 2, 2, 2, 2, 1283]),
  (41047,[2, 3, 6841]),
  (41011,[2, 3, 5, 1367]),
  (40939,[2, 3, 6823]),
  (40847,[2, 13, 1571]),
  (40823,[2, 20411]),
  (40739,[2, 20369]),
  (40709,[2, 2, 10177]),
  (40697,[2, 2, 2, 5087]),
  (40499,[2, 20249]),
  (40423,[2, 3, 6737]),
  (40343,[2, 23, 877]),
  (40127,[2, 20063]),
  (39983,[2, 19991]),
  (39869,[2, 2, 9967]),
  (39829,[2, 2, 3, 3319]),
  (39779,[2, 19889]),
  (39749,[2, 2, 19, 523]),
  (39727,[2, 3, 3, 2207]),
  (39623,[2, 11, 1801]),
  (39503,[2, 19751]),
  (39419,[2, 19709]),
  (39113,[2, 2, 2, 4889]),
  (39047,[2, 7, 2789]),
  (38993,[2, 2, 2, 2, 2437]),
  (38953,[2, 2, 2, 3, 3, 541]),
  (38891,[2, 5, 3889]),
  (38833,[2, 2, 2, 2, 3, 809]),
  (38821,[2, 2, 3, 5, 647]),
  (38783,[2, 19391]),
  (38749,[2, 2, 3, 3229]),
  (38713,[2, 2, 2, 3, 1613]),
  (38699,[2, 11, 1759]),
  (38669,[2, 2, 7, 1381]),
  (38651,[2, 5, 5, 773]),
  (38543,[2, 7, 2753]),
  (38393,[2, 2, 2, 4799]),
  (38327,[2, 19163]),
  (38303,[2, 11, 1741]),
  (38189,[2, 2, 9547]),
  (38183,[2, 17, 1123]),
  (38177,[2, 2, 2, 2, 2, 1193]),
  (38167,[2, 3, 6361]),
  (37993,[2, 2, 2, 3, 1583]),
  (37691,[2, 5, 3769]),
  (37663,[2, 3, 6277]),
  (37619,[2, 7, 2687]),
  (37607,[2, 18803]),
  (37589,[2, 2, 9397]),
  (37579,[2, 3, 6263]),
  (37463,[2, 18731]),
  (37379,[2, 11, 1699]),
  (37309,[2, 2, 3, 3109]),
  (37223,[2, 37, 503]),
  (37189,[2, 2, 3, 3, 1033]),
  (37139,[2, 31, 599]),
  (37097,[2, 2, 2, 4637]),
  (37087,[2, 3, 7, 883]),
  (36979,[2, 3, 6163]),
  (36931,[2, 3, 5, 1231]),
  (36899,[2, 19, 971]),
  (36887,[2, 18443]),
  (36833,[2, 2, 2, 2, 2, 1151]),
  (36749,[2, 2, 9187]),
  (36629,[2, 2, 9157]),
  (36527,[2, 7, 2609]),
  (36497,[2, 2, 2, 2, 2281]),
  (36389,[2, 2, 11, 827]),
  (36383,[2, 18191]),
  (36299,[2, 18149]),
  (36269,[2, 2, 9067]),
  (36263,[2, 18131]),
  (36229,[2, 2, 3, 3019]),
  (36137,[2, 2, 2, 4517]),
  (36017,[2, 2, 2, 2, 2251]),
  (35593,[2, 2, 2, 3, 1483]),
  (35537,[2, 2, 2, 2, 2221]),
  (35339,[2, 17669]),
  (35327,[2, 17, 1039]),
  (35171,[2, 5, 3517]),
  (35069,[2, 2, 11, 797]),
  (35059,[2, 3, 5843]),
  (34949,[2, 2, 8737]),
  (34739,[2, 11, 1579]),
  (34703,[2, 17351]),
  (34589,[2, 2, 8647]),
  (34583,[2, 17291]),
  (34549,[2, 2, 3, 2879]),
  (34537,[2, 2, 2, 3, 1439]),
  (34421,[2, 2, 5, 1721]),
  (34367,[2, 17183]),
  (34313,[2, 2, 2, 4289]),
  (34297,[2, 2, 2, 3, 1429]),
  (34259,[2, 7, 2447]),
  (34127,[2, 113, 151]),
  (33941,[2, 2, 5, 1697]),
  (33863,[2, 16931]),
  (33851,[2, 5, 5, 677]),
  (33829,[2, 2, 3, 2819]),
  (33767,[2, 16883]),
  (33739,[2, 3, 5623]),
  (33647,[2, 16823]),
  (33629,[2, 2, 7, 1201]),
  (33623,[2, 16811]),
  (33577,[2, 2, 2, 3, 1399]),
  (33503,[2, 7, 2393]),
  (33487,[2, 3, 5581]),
  (33343,[2, 3, 5557]),
  (33149,[2, 2, 8287]),
  (33113,[2, 2, 2, 4139]),
  (32993,[2, 2, 2, 2, 2, 1031]),
  (32789,[2, 2, 7, 1171]),
  (32779,[2, 3, 3, 3, 607]),
  (32749,[2, 2, 3, 2729]),
  (32647,[2, 3, 5441]),
  (32633,[2, 2, 2, 4079]),
  (32611,[2, 3, 5, 1087]),
  (32531,[2, 5, 3253]),
  (32503,[2, 3, 5417]),
  (32381,[2, 2, 5, 1619]),
  (32303,[2, 31, 521]),
  (32183,[2, 16091]),
  (32099,[2, 11, 1459]),
  (32069,[2, 2, 8017]),
  (32057,[2, 2, 2, 4007]),
  (32051,[2, 5, 5, 641]),
  (31847,[2, 15923]),
  (31793,[2, 2, 2, 2, 1987]),
  (31687,[2, 3, 5281]),
  (31657,[2, 2, 2, 3, 1319])]
    hn0 hr hcap (by decide +kernel)

theorem exclusion (k a b : ℕ) (hk : 3 ≤ k)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ))
    (hne : a ≠ b) (hp : valid k a b) :
    10^1082 < k+1 ∧ restrict (k+1) := by
  have hr : restrict (k+1) := slinko hk ha hb hne hp
  exact ⟨huge (start hk ha hb hne hp) hr,hr⟩

end Permute

theorem OMA.solution : OMA.R_oeis_a003459_R1_H2_R1.H1 := by
  intro k a b hk ha hb hne h
  obtain ⟨hl,hr⟩ := Permute.exclusion k a b hk ha hb hne h
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 525 ≤ 1082)).trans_lt hl,hr⟩

