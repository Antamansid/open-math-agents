import OMAReductions.R_OeisA80101_conjecture_R1_H2_R1
import Mathlib

/-! Local isolation of higher prime powers in the mixed branch of A080101.
One prime on each side suffices, provided there is no other composite
prime power between those two primes. No prime counting table is used. -/

namespace OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1

-- Exhaustion of prime bases. The factorial sieve avoids repeated
-- primality decisions on the base in the finite coverage check.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem covered1 (b : Fin 1001) (hb : b.val.Prime) (e : Fin 30) (he : e.val = 3)
    (lo : 100000 < b.val ^ e.val) (hi : b.val ^ e.val ≤ 10^9) :
    b.val ^ e.val ∈ ([103823, 148877, 205379, 226981, 300763, 357911, 389017, 493039, 571787, 704969, 912673, 1030301, 1092727, 1225043, 1295029, 1442897, 2048383, 2248091, 2571353, 2685619, 3307949, 3442951, 3869893, 4330747, 4657463, 5177717, 5735339, 5929741, 6967871, 7189057, 7645373, 7880599, 9393931, 11089567, 11697083, 12008989, 12649337, 13651919, 13997521, 15813251, 16974593, 18191447, 19465109, 19902511, 21253933, 22188041, 22665187, 25153757, 28934443, 30080231, 30664297, 31855013, 36264691, 38272753, 41781923, 42508549, 43986977, 46268279, 49430863, 51895117, 54439939, 56181887, 58863869, 62570773, 64481201, 68417929, 73560059, 74618461, 80062991, 81182737, 84604519, 86938307, 90518849, 95443993, 97972181, 99252847, 101847563, 109902239, 115501303, 118370771, 124251499, 127263527, 131872229, 141420761, 143055667, 158340421, 163667323, 172808693, 178453547, 184220009, 186169411, 192100033, 202262003, 208527857, 214921799, 217081801, 223648543, 230346397, 234885113, 237176659, 251239591, 263374721, 265847707, 270840023, 278445077, 286191179, 288804781, 304821217, 310288733, 318611987, 329939371, 344472101, 356400829, 371694959, 384240583, 393832837, 403583419, 410172407, 423564751, 433798093, 440711081, 454756609, 461889917, 487443403, 506261573, 529475129, 533411731, 553387661, 557441767, 565609283, 569722789, 590589719, 620650477, 629422793, 633839779, 642735647, 674526133, 683797841, 688465387, 697864103, 746142643, 756058031, 776151559, 801765089, 822656953, 833237621, 849278123, 865523177, 904231063, 915498611, 932574833, 949862087, 973242271, 991026973] : List ℕ) := by
  let L : List ℕ := [103823, 148877, 205379, 226981, 300763, 357911, 389017, 493039, 571787, 704969, 912673, 1030301, 1092727, 1225043, 1295029, 1442897, 2048383, 2248091, 2571353, 2685619, 3307949, 3442951, 3869893, 4330747, 4657463, 5177717, 5735339, 5929741, 6967871, 7189057, 7645373, 7880599, 9393931, 11089567, 11697083, 12008989, 12649337, 13651919, 13997521, 15813251, 16974593, 18191447, 19465109, 19902511, 21253933, 22188041, 22665187, 25153757, 28934443, 30080231, 30664297, 31855013, 36264691, 38272753, 41781923, 42508549, 43986977, 46268279, 49430863, 51895117, 54439939, 56181887, 58863869, 62570773, 64481201, 68417929, 73560059, 74618461, 80062991, 81182737, 84604519, 86938307, 90518849, 95443993, 97972181, 99252847, 101847563, 109902239, 115501303, 118370771, 124251499, 127263527, 131872229, 141420761, 143055667, 158340421, 163667323, 172808693, 178453547, 184220009, 186169411, 192100033, 202262003, 208527857, 214921799, 217081801, 223648543, 230346397, 234885113, 237176659, 251239591, 263374721, 265847707, 270840023, 278445077, 286191179, 288804781, 304821217, 310288733, 318611987, 329939371, 344472101, 356400829, 371694959, 384240583, 393832837, 403583419, 410172407, 423564751, 433798093, 440711081, 454756609, 461889917, 487443403, 506261573, 529475129, 533411731, 553387661, 557441767, 565609283, 569722789, 590589719, 620650477, 629422793, 633839779, 642735647, 674526133, 683797841, 688465387, 697864103, 746142643, 756058031, 776151559, 801765089, 822656953, 833237621, 849278123, 865523177, 904231063, 915498611, 932574833, 949862087, 973242271, 991026973]
  let test := fun n : ℕ => n ≤ 31 ∧ n.Prime ∨ 31 < n ∧ n.gcd (Nat.factorial 31) = 1
  have good : test b.val := by
    rcases le_or_gt b.val 31 with le|gt
    · exact Or.inl ⟨le,hb⟩
    · exact Or.inr ⟨gt,hb.coprime_iff_not_dvd.mpr fun hd => gt.not_ge (hb.dvd_factorial.mp hd)⟩
  have evalAll : ∀ a : Fin 1001, test a.val → ∀ i : Fin 30, i.val = 3 →
      100000 < a.val ^ i.val → a.val ^ i.val ≤ 10^9 → a.val ^ i.val ∈ L := by
    dsimp only [test,L]
    decide +kernel
  exact evalAll b good e he lo hi

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem covered2 (b : Fin 1001) (hb : b.val.Prime) (e : Fin 30) (he : 4 ≤ e.val)
    (lo : 100000 < b.val ^ e.val) (hi : b.val ^ e.val ≤ 10^9) :
    b.val ^ e.val ∈ ([117649, 130321, 131072, 161051, 177147, 262144, 279841, 371293, 390625, 524288, 531441, 707281, 823543, 923521, 1048576, 1419857, 1594323, 1771561, 1874161, 1953125, 2097152, 2476099, 2825761, 3418801, 4194304, 4782969, 4826809, 4879681, 5764801, 6436343, 7890481, 8388608, 9765625, 12117361, 13845841, 14348907, 16777216, 19487171, 20151121, 20511149, 24137569, 25411681, 28398241, 28629151, 33554432, 38950081, 40353607, 43046721, 47045881, 47458321, 48828125, 62742241, 62748517, 67108864, 69343957, 88529281, 104060401, 112550881, 115856201, 129140163, 131079601, 134217728, 141158161, 147008443, 148035889, 163047361, 214358881, 229345007, 244140625, 260144641, 268435456, 282475249, 294499921, 352275361, 373301041, 387420489, 410338673, 418195493, 492884401, 519885601, 536870912, 594823321, 607573201, 705911761, 714924299, 777796321, 815730721, 844596301, 887503681, 893871739, 895745041] : List ℕ) := by
  let L : List ℕ := [117649, 130321, 131072, 161051, 177147, 262144, 279841, 371293, 390625, 524288, 531441, 707281, 823543, 923521, 1048576, 1419857, 1594323, 1771561, 1874161, 1953125, 2097152, 2476099, 2825761, 3418801, 4194304, 4782969, 4826809, 4879681, 5764801, 6436343, 7890481, 8388608, 9765625, 12117361, 13845841, 14348907, 16777216, 19487171, 20151121, 20511149, 24137569, 25411681, 28398241, 28629151, 33554432, 38950081, 40353607, 43046721, 47045881, 47458321, 48828125, 62742241, 62748517, 67108864, 69343957, 88529281, 104060401, 112550881, 115856201, 129140163, 131079601, 134217728, 141158161, 147008443, 148035889, 163047361, 214358881, 229345007, 244140625, 260144641, 268435456, 282475249, 294499921, 352275361, 373301041, 387420489, 410338673, 418195493, 492884401, 519885601, 536870912, 594823321, 607573201, 705911761, 714924299, 777796321, 815730721, 844596301, 887503681, 893871739, 895745041]
  let test := fun n : ℕ => n ≤ 31 ∧ n.Prime ∨ 31 < n ∧ n.gcd (Nat.factorial 31) = 1
  have good : test b.val := by
    rcases le_or_gt b.val 31 with le|gt
    · exact Or.inl ⟨le,hb⟩
    · exact Or.inr ⟨gt,hb.coprime_iff_not_dvd.mpr fun hd => gt.not_ge (hb.dvd_factorial.mp hd)⟩
  have evalAll : ∀ a : Fin 1001, test a.val → ∀ i : Fin 30, 4 ≤ i.val →
      100000 < a.val ^ i.val → a.val ^ i.val ≤ 10^9 → a.val ^ i.val ∈ L := by
    dsimp only [test,L]
    decide +kernel
  exact evalAll b good e he lo hi

def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → e = 3 → 100000 < p^e → p^e ≤ 10^9 →
    ∃ l r : ℕ, l.Prime ∧ r.Prime ∧ l < p^e ∧ p^e < r ∧
      ∀ y : ℕ, IsPrimePow y → ¬ y.Prime → l < y → y < r → y = p^e

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → 4 ≤ e → 100000 < p^e → p^e ≤ 10^9 →
    ∃ l r : ℕ, l.Prime ∧ r.Prime ∧ l < p^e ∧ p^e < r ∧
      ∀ y : ℕ, IsPrimePow y → ¬ y.Prime → l < y → y < r → y = p^e

def H3 : Prop :=
  let C := Nat.nth (fun x : ℕ => IsPrimePow x ∧ ¬x.Prime)
  let high := fun x : ℕ => 10^9 < x ∧ ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p^k = x
  ∀ j, Nat.nth Nat.Prime 100000 < C j →
    (high (C j) ∨ high (C (j+1)) ∨ high (C (j+2))) →
    ∃ t : ℕ, t.Prime ∧ C j < t ∧ t < C (j+2)

theorem main : H1 → H2 → H3 → OMA.R_OeisA80101_conjecture_R1_H2_R1.H2 := by
  intro cubes higher tail
  let Q := fun x : ℕ => IsPrimePow x ∧ ¬x.Prime
  let C := Nat.nth Q
  let high := fun x : ℕ => ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p^k = x
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA80101.conjecture.R1.H2.R1.lean
  -- Credit: @William7743, infinitude via powers of two.
  have inf : (Set.ofPred Q).Infinite := by
    let f := fun k : ℕ => 2^(k+2)
    have inj : Function.Injective f := by
      intro i j h
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) h
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro n ⟨k,rfl⟩
    exact ⟨(isPrimePow_nat_iff _).mpr ⟨2,k+2,Nat.prime_two,by omega,rfl⟩,
      Nat.Prime.not_prime_pow (by omega : 2 ≤ k+2)⟩
  intro j hj mix
  change Nat.nth Nat.Prime 100000 < C j at hj
  change high (C j) ∨ high (C (j+1)) ∨ high (C (j+2)) at mix
  change ∃ t : ℕ, t.Prime ∧ C j < t ∧ t < C (j+2)
  have cut : 100000 < C j :=
    lt_of_le_of_lt (Nat.le_nth fun h => (Nat.infinite_setOfPred_prime h).elim) hj
  have sm : StrictMono C := fun _ _ h => (Nat.nth_lt_nth inf).mpr h
  have ends : C j < C (j+2) := sm (by omega)
  by_contra miss
  have huge (x : ℕ) (lo : C j ≤ x) (hi : x ≤ C (j+2)) (h : high x) :
      10^9 < x ∧ high x := by
    refine ⟨?_,h⟩
    by_contra! small
    obtain ⟨p,e,pr,ge,rfl⟩ := h
    have window : ∃ l r : ℕ, l.Prime ∧ r.Prime ∧ l < p^e ∧ p^e < r ∧
        ∀ y : ℕ, IsPrimePow y → ¬ y.Prime → l < y → y < r → y = p^e := by
      by_cases three : e = 3
      · exact cubes p e pr three (by omega) small
      · exact higher p e pr (by omega) (by omega) small
    obtain ⟨l,r,pl,rr,lx,xr,unique⟩ := window
    have le : l ≤ C j := le_of_not_gt (fun hl => miss ⟨l,pl,hl,lx.trans_le hi⟩)
    have re : C (j+2) ≤ r := le_of_not_gt (fun hr => miss ⟨r,rr,lo.trans_lt xr,hr⟩)
    obtain ⟨a,b⟩ := (show Q (C j) from Nat.nth_mem_of_infinite inf j)
    obtain ⟨c,d⟩ := (show Q (C (j+2)) from Nat.nth_mem_of_infinite inf (j+2))
    have L := unique _ a b (le.lt_of_ne (by rintro eq; exact b (eq ▸ pl))) (ends.trans_le re)
    have R := unique _ c d (le.trans_lt ends) (re.lt_of_ne (by rintro eq; exact d (eq.symm ▸ rr)))
    exact ends.ne (L.trans R.symm)
  apply miss
  apply tail j hj
  rcases mix with a|b|c
  · exact Or.inl (huge _ le_rfl ends.le a)
  · exact Or.inr (Or.inl (huge (C (j+1)) (sm.monotone (by omega)) (sm.monotone (by omega)) b))
  · exact Or.inr (Or.inr (huge _ ends.le le_rfl c))

end OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1
