import OMAReductions.R_OeisA262446_conjecture_2_R2

import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bf6e5b29d4083161e47677d25499497c136347c/proofs/OeisA262446.conjecture_1.R1.H1.lean#L3-L590 (via LTS Wiki)
-- Reuse @Dolcruz's certified count table only. The new certificates use two distinct pairs.
/-!
Prime counts for A262446.

The prime counts b(n) = pi(T(n)+1) are certified by a windowed bitmask sieve
and population count, all evaluated by the ordinary Lean kernel using decide +kernel.
The five windows cover all required counts through 4501501. A new witness check follows.

Credit: @Dolcruz

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the notice are written as single quotes, since this repository forbids the
double-quote character.) Changes in this certificate: one triangular point sequence shifted by two, a smaller
sieving-prime bound, five count windows, and explicit additive witness pairs for every
integer in the complete required range. The implementation is adapted from the accepted
proof proofs/oeis-a262999.lean in lefttosolve2/open-math-agents.
-/

namespace A262446Certificate


/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `2300` -/

/-- The prime bitmask of `[0, 2300)`, sieved by `2, ..., 47`. -/
def smallSieve : ℕ := sieveW 0 2300 (List.range' 2 46)

theorem testBit_smallSieve {i : ℕ} (hi : i < 2300) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 46, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 2300 → p ∈ List.range' 2 46 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 46, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 2300) _ hall h2, zero_add]


/-- The primes below `2300`. -/
def ds : List ℕ := (List.range 2300).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 2300).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 2300 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `2300 ^ 2`. -/
def NMax : ℕ := 2300 * 2300

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


def f (n : ℕ) : ℕ := n * (n + 1) / 2 + 2

theorem count_f (n : ℕ) : Nat.count Nat.Prime (f n) = OeisA262446.b n := rfl

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0

set_option maxRecDepth 10000 in
def L0 : List ℕ := [1,2,4,5,6,8,10,12,14,16,19,22,24,27,30,33,36,39,43,47,50,54,59,62,66,70,75,79,84,90,94,99,102,108,115,121,126,131,137,142,149,154,161,167,174,180,189,193,200,205,217,220,226,235,242,251,259,267,274,282,290,297,306,313,324,329,338,348,358,367,375,381,393,403,414,423,431,440,446,457,467,478,487,500,510,522,531,542,552,564,574,587,596,607,618,630,640,650,662,676,686,697,708,721,734,747,758,775,783,796,809,824,836,847,859,873,887,903,914,928,938,950,968,982,994,1007,1022,1035,1049,1061,1077,1094,1108,1124,1138,1152,1170,1184,1199,1218,1231,1246,1262,1277,1290,1308,1322,1337,1354,1369,1383,1398,1411,1430,1446,1463,1480,1500,1519,1532,1553,1570,1586,1602,1619,1637,1655,1670,1683,1701,1720,1743,1757,1776,1800,1816,1837,1857,1876,1891,1908,1926,1943,1962,1981,2000,2021,2039,2057,2080,2101,2122,2137,2152,2169,2188,2213,2230,2250,2272,2293,2313,2331,2352,2373,2394,2417,2438,2460,2484,2503,2524,2547,2565,2591,2609,2631,2654,2680,2700,2721,2738,2760,2781,2803,2825,2847,2869,2893,2915,2939,2963,2984,3004,3022,3053,3074,3095,3124,3148,3169,3195,3217,3238,3259,3282,3302,3330,3352,3380,3402,3424,3447,3476,3503,3525,3553,3578,3607,3633,3653,3679,3707,3732,3754,3780,3801,3829,3854,3879,3908,3935,3960,3990,4010,4034,4059,4086,4112,4141,4166,4196,4221,4242,4266,4295,4324,4353,4381,4411,4445,4473,4502,4522,4550,4572,4604,4632,4661,4687,4714,4739,4765,4794,4822,4849,4874,4905,4935,4963,4990,5022,5051,5081,5110,5142,5172,5197,5224,5255,5289,5319,5349,5375,5406,5437,5466,5497,5521,5557,5585,5615,5641,5679,5709,5741,5776,5811,5836,5870,5903,5933,5963,5997,6033,6060,6091,6121,6152,6179,6214,6244,6273,6304,6333,6369,6407,6434,6463,6492,6526,6563,6596,6624,6656,6691,6727,6762,6794,6822,6855,6886,6914,6949,6986,7017,7053,7091,7128,7164,7197,7232,7260,7295,7330,7363,7400,7434,7472,7503,7537,7571,7606,7649,7681,7714,7746,7782,7814,7852,7885,7926,7965,8000,8038,8078,8109,8146,8178,8214,8250,8283,8321,8357,8393,8429,8464,8502,8543,8570,8605,8644,8686,8726,8763,8798,8835,8870,8908,8949,8992,9033,9065,9102,9143,9185,9222,9261,9300,9340,9373,9410,9444,9482,9526,9563,9601,9641,9675,9716,9759,9804,9841,9872,9911,9952,9989,10031,10073,10109,10151,10193,10229,10265,10306,10344,10389,10430,10465,10508,10549,10586,10627,10668,10709,10752,10790,10828,10868,10909,10958,10995,11033,11077,11121,11159,11200,11243,11282,11326,11367,11411,11458,11501,11544,11583,11630,11671,11712,11756,11800,11843,11886,11921,11969,12007,12055,12101,12146,12186,12233,12271,12314,12355,12403,12449,12488,12535,12572,12618,12665,12714,12761,12805,12846,12896,12934,12978,13022,13071,13117,13166,13210,13252,13289,13337,13378,13422,13467,13516,13559,13603,13651,13693,13738,13789,13838,13887,13930,13979,14031,14077,14123,14168,14215,14260,14307,14357,14396,14442,14493,14535,14582,14623,14677,14721,14770,14817,14862,14909,14956,15005,15057,15094,15144,15185,15233,15287,15333,15374,15418,15465,15517,15570,15615,15665,15716,15765,15812,15864,15912,15952,16002,16062,16108,16151,16202,16257,16313,16366,16410,16451,16504,16559,16604,16656,16706,16758,16810,16869,16915,16970,17014,17064,17116,17172,17216,17267,17318,17369,17424,17475,17526,17573,17625,17678,17727,17779,17832,17884,17932,17989,18035,18084,18141,18189,18236,18289,18342,18391,18446,18502,18552,18611,18664,18716,18774,18835,18887,18940,18993,19036,19090,19145,19202,19250,19299,19349,19406,19455,19508,19563,19624,19675,19729,19787,19836,19899,19947,20003,20058,20114,20167,20220,20271,20330,20389,20452,20510,20563,20618,20669,20715,20770,20827,20880,20929,20983,21032,21093,21149,21203,21258,21314,21376,21435,21488,21542,21605,21659,21716,21773,21830,21891,21953,22011,22065,22114,22179,22235,22288,22347,22400,22466,22522,22578,22630,22685,22749,22801,22858,22914,22970,23024,23080,23141,23197,23259,23319,23375,23442,23508,23564,23626,23683,23744,23801,23862,23918,23973,24031,24093,24156,24213,24270,24330,24384,24443,24504,24567,24632,24693,24747,24809,24871,24930,24986,25039,25093,25160,25218,25286,25346,25402,25463,25516,25580,25639,25696,25762,25815,25877,25932,25990,26054,26120,26178,26242,26308,26373,26438,26500,26566,26630,26682,26747,26805,26870,26924,26990,27051,27122,27185,27245,27307,27373,27442,27506,27577,27645,27703,27768,27834,27894,27951,28026,28092,28150,28219,28286,28344,28412,28478,28542,28607,28666,28729,28792,28858,28922,28991,29056,29118,29178,29241,29307,29377,29435,29502,29568,29630,29702,29770,29831,29896,29964,30024,30098,30165,30232,30299,30369,30436,30497,30555,30623,30695,30755,30810,30877,30949,31012,31079,31147,31216,31284,31356,31421,31483,31542,31599,31664,31734,31801,31864,31943,32009,32079,32141,32207,32280,32346,32412,32473,32542,32613,32682,32752,32826,32884,32949,33016,33089,33163,33230,33308,33385,33450,33522,33585,33653,33722,33794,33864,33928,33988,34057,34125,34200,34257,34328,34389,34463,34537,34610,34681,34754,34826,34885,34956,35031,35101,35169,35242,35320,35389,35459,35529,35593,35672,35746,35819,35882,35951,36025,36086,36172,36243,36316,36394,36471,36541,36625,36694,36764,36826,36894,36971,37047,37119,37197,37278,37356,37418,37483,37552,37618,37694,37773,37851,37918,37979,38053,38129,38196,38278,38343,38418,38483,38555,38620,38686,38769,38853,38925,38987,39070,39151,39220,39304,39381,39453,39523,39604,39686,39765,39829,39907,39983,40060,40135,40212,40288,40364,40422,40494,40570,40653,40731,40808,40886,40955,41031,41107,41192,41273,41343,41418,41497,41580,41658,41724,41795,41871,41957,42029,42106,42181,42251,42334,42413,42479,42562,42640,42708,42794,42885,42956,43038,43114,43194,43276,43351,43420,43507,43592,43667,43740,43817,43901,43973,44055,44134,44203,44279,44371,44441,44521,44592,44668,44753,44835,44908,44980,45058,45136,45215,45298,45379,45461,45535,45618,45700,45765,45858,45928,46004,46093,46177,46241,46329,46409,46490,46566,46636,46720,46801,46891,46972,47060,47137,47213,47296,47379,47458,47539,47620,47708,47785,47872,47948,48037,48123,48215,48291,48368,48445,48522,48613,48694,48779,48860,48946,49020,49101,49185,49268,49352,49437,49521,49599,49684,49768,49857,49938,50022,50105,50185,50268,50360,50450,50525,50607,50695,50775,50850,50940,51022,51098,51179,51258,51341,51413,51508,51589,51676,51766,51850,51939,52004,52088,52169,52250,52326,52419,52508,52590,52683,52764,52852,52933,53020,53104,53195,53275,53358,53444,53526,53621,53702,53790,53879,53972,54052,54139,54217,54301,54389,54480,54565,54649,54738,54820,54899,54994,55092,55181,55266,55350,55435,55527,55612,55702,55789,55871,55960,56047,56139,56229,56313,56405,56483,56569,56657,56748,56833,56936,57021,57107,57206,57290,57388,57474,57567,57642,57732,57824,57901,57985,58073,58172,58257,58355,58448,58533,58627,58716,58802,58889,58980,59068,59161,59257,59340,59429,59526,59614,59701,59785,59864,59945,60032,60121,60215,60301,60402,60487,60588,60679,60757,60846,60938,61036,61135,61220,61316,61411,61510,61596,61690,61786,61878,61967,62061,62146,62232,62329,62424,62507,62608,62697,62794,62891,62974,63070,63165,63258,63348,63445,63544,63634,63734,63828,63911,64019,64103,64189,64282,64386,64471,64558,64655,64752,64844,64940,65030,65121,65219,65308,65407,65503,65599,65697,65793,65894,65989,66080,66168,66263,66371,66465,66550,66645,66734,66829,66920,67015,67113,67209,67300,67391,67489,67585,67679,67775,67865,67959,68054,68156,68247,68344,68443,68551,68634,68739,68834,68937,69036,69138,69222,69321,69410,69518,69613,69707,69810,69912,70006,70106,70194,70296,70396,70496,70584,70683,70784,70885,70983,71073,71176,71262,71359,71454,71546,71649,71748,71856,71962,72061,72164,72254,72340,72436,72538,72641,72737,72835,72940,73043,73148,73249,73339,73441,73539,73633,73730,73840,73931,74028,74128,74223,74331,74433,74535,74627,74718,74816,74916,75023,75121,75218,75315,75405,75504,75603,75709,75812,75917,76019,76118,76214,76316,76417,76530,76625,76733,76832,76919,77026,77113,77217,77316,77412,77517,77617,77712,77818,77918,78018,78118,78219,78326,78433,78531,78639,78747,78844,78944,79055,79168,79268,79372,79478,79581,79685,79791,79884,79995,80105,80206,80306,80414,80518,80619,80726,80826,80923,81032,81133,81237,81339,81433,81542,81644,81752,81856,81958,82062]

set_option maxRecDepth 10000 in
def L1 : List ℕ := [82171,82266,82364,82469,82573,82672,82781,82886,82980,83080,83194,83294,83398,83504,83616,83718,83820,83932,84045,84143,84246,84366,84472,84573,84672,84780,84885,84980,85095,85202,85320,85432,85535,85633,85747,85849,85962,86071,86181,86288,86401,86506,86623,86731,86838,86944,87056,87151,87268,87365,87469,87573,87679,87793,87899,88011,88125,88233,88343,88447,88553,88654,88765,88869,88979,89079,89186,89292,89412,89514,89624,89732,89849,89963,90071,90183,90307,90419,90529,90635,90747,90856,90961,91065,91177,91288,91404,91524,91638,91751,91865,91972,92089,92201,92311,92420,92533,92642,92755,92858,92968,93073,93180,93286,93391,93495,93601,93712,93832,93951,94062,94181,94285,94394,94505,94612,94724,94842,94944,95056,95173,95275,95376,95477,95594,95711,95821,95930,96045,96152,96272,96392,96510,96615,96716,96844,96951,97075,97188,97296,97413,97519,97651,97763,97878,97996,98105,98225,98325,98436,98551,98661,98778,98892,99005,99125,99244,99358,99465,99579,99687,99803,99916,100026,100144,100261,100373,100489,100595,100712,100836,100949,101058,101165,101286,101403,101504,101643,101756,101868,101984,102095,102204,102324,102442,102546,102668,102784,102904,103028,103145,103254,103364,103479,103587,103706,103819,103938,104067,104171,104291,104407,104523,104647,104758,104877,104993,105108,105222,105339,105458,105586,105710,105830,105934,106051,106175,106289,106402,106524,106632,106756,106885,107021,107146,107254,107369,107484,107591,107713,107832,107952,108081,108179,108288,108402,108518,108638,108757,108879,109007,109121,109236,109366,109492,109625,109741,109864,109978,110097,110213,110334,110464,110573,110702,110817,110934,111073,111180,111298,111418,111553,111669,111800,111913,112028,112139,112268,112386,112491,112627,112756,112873,113001,113121,113237,113355,113491,113612,113742,113863,113987,114097,114216,114340,114464,114602,114725,114848,114975,115094,115226,115340,115465,115582,115698,115813,115947,116061,116181,116304,116416,116531,116655,116780,116905,117033,117152,117261,117386,117515,117643,117759,117888,118002,118139,118260,118398,118505,118628,118757,118885,118994,119120,119255,119378,119498,119623,119741,119866,119985,120111,120228,120343,120483,120591,120709,120846,120965,121088,121208,121352,121493,121608,121732,121854,121987,122100,122224,122347,122476,122602,122728,122854,122986,123118,123245,123367,123499,123640,123765,123872,123995,124114,124247,124374,124502,124625,124752,124882,125017,125151,125263,125391,125510,125631,125759,125907,126042,126166,126284,126421,126548,126685,126814,126941,127050,127189,127315,127430,127564,127693,127817,127946,128084,128218,128357,128470,128599,128728,128860,128987,129106,129240,129366,129490,129620,129744,129874,130005,130131,130257,130385,130514,130640,130764,130903,131034,131158,131282,131425,131567,131698,131838,131965,132088,132215,132329,132447,132583,132711,132841,132972,133099,133232,133368,133498,133634,133768,133902,134036,134161,134290,134419,134556,134683,134821,134949,135089,135222,135344,135480,135618,135754,135889,136014,136152,136278,136399,136538,136664,136814,136952,137088,137222,137361,137489,137614,137735,137860,137991,138135,138266,138406,138540,138670,138805,138948,139083,139221,139351,139484,139624,139772,139907,140033,140165,140293,140431,140573,140697,140838,140967,141104,141239,141382,141513,141657,141789,141920,142049,142177,142311,142438,142580,142720,142858,142995,143137,143280,143404,143542,143670,143804,143958,144098,144233,144363,144496,144629,144767,144910,145048,145183,145329,145459,145591,145721,145872,146003,146130,146269,146411,146537,146677,146804,146930,147063,147189,147328,147460,147609,147755,147890,148019,148162,148296,148436,148573,148719,148867,149002,149139,149277,149414,149570,149699,149835,149988,150131,150266,150404,150545,150672,150810,150958,151093,151242,151389,151524,151652,151793,151935,152067,152210,152336,152478,152609,152754,152891,153035,153176,153310,153459,153599,153737,153880,154021,154149,154279,154431,154564,154704,154839,154989,155131,155270,155411,155546,155681]

set_option maxRecDepth 10000 in
def L2 : List ℕ := [155821,155968,156112,156257,156396,156539,156674,156814,156962,157109,157239,157380,157516,157667,157808,157949,158094,158225,158377,158512,158655,158802,158961,159094,159233,159370,159513,159659,159814,159967,160103,160249,160382,160517,160664,160807,160953,161099,161249,161381,161516,161662,161802,161949,162094,162239,162378,162524,162647,162792,162934,163076,163234,163383,163529,163653,163798,163938,164073,164215,164360,164509,164663,164803,164946,165099,165247,165387,165529,165668,165817,165964,166098,166236,166386,166546,166701,166849,166983,167134,167287,167438,167594,167748,167899,168037,168177,168314,168447,168590,168738,168886,169034,169178,169317,169468,169630,169773,169907,170057,170210,170356,170492,170640,170778,170919,171064,171204,171356,171505,171641,171796,171946,172091,172232,172386,172530,172663,172815,172963,173098,173258,173395,173555,173697,173858,174006,174159,174308,174449,174586,174738,174882,175040,175189,175331,175492,175649,175798,175936,176076,176243,176386,176537,176684,176833,176965,177113,177272,177422,177581,177726,177882,178024,178175,178321,178466,178613,178763,178906,179058,179206,179362,179511,179661,179817,179977,180124,180274,180433,180578,180740,180882,181021,181176,181320,181473,181621,181769,181922,182068,182230,182383,182531,182673,182829,182984,183133,183289,183450,183591,183742,183899,184057,184203,184341,184498,184653,184828,184968,185134,185290,185435,185588,185738,185878,186032,186189,186326,186487,186640,186798,186942,187094,187253,187415,187558,187720,187871,188026,188181,188346,188503,188671,188826,188975,189128,189282,189430,189594,189747,189902,190051,190200,190348,190502,190654,190806,190975,191132,191274,191427,191586,191735,191887,192060,192220,192368,192514,192676,192832,193003,193155,193308,193464,193621,193795,193950,194100,194256,194414,194560,194697,194857,195015,195170,195329,195481,195643,195799,195963,196118,196283,196436,196596,196757,196903,197073,197231,197390,197547,197707,197868,198035,198177,198337,198483,198642,198798,198954,199095,199246,199414,199579,199731,199894,200038,200202,200351,200510,200670,200839,200992,201156,201320,201472,201629,201782,201943,202099,202255,202424,202577,202724,202888,203047,203196,203373,203527,203701,203859,204024,204197,204365,204519,204683,204852,205022,205177,205316,205486,205652,205827,205999,206155,206313,206464,206625,206795,206951,207112,207261,207419,207583,207744,207913,208069,208218,208392,208534,208690,208852,209016,209175,209341,209504,209656,209817,209972,210143,210300,210464,210626,210795,210949,211103,211267,211438,211600,211768,211931,212081,212247,212399,212568,212741,212895,213047,213214,213366,213539,213700,213863,214009,214179,214346,214516,214679,214851,215006,215169,215326,215490,215666,215834,215996,216146,216313,216478,216643,216817,216979,217150,217312,217473,217650,217811,217963,218121,218293,218443,218619,218781,218939,219105,219259,219430,219588,219766,219924,220085,220242,220415,220574,220741,220908,221063,221212,221387,221562,221729,221918,222083,222254,222411,222581,222757,222927,223097,223262,223422,223562,223744,223916,224085,224252,224409,224583,224766,224932,225097,225256,225422,225600,225761,225927,226082,226256,226419,226586]

set_option maxRecDepth 10000 in
def L3 : List ℕ := [226755,226918,227102,227272,227434,227602,227762,227946,228102,228276,228457,228617,228788,228944,229131,229292,229465,229638,229810,229979,230156,230331,230510,230669,230852,231030,231187,231368,231538,231705,231875,232042,232219,232381,232554,232740,232918,233073,233235,233411,233574,233747,233907,234081,234259,234428,234595,234774,234940,235108,235278,235467,235628,235794,235963,236133,236320,236484,236645,236820,236975,237142,237316,237487,237665,237844,238017,238181,238346,238519,238701,238872,239036,239199,239367,239541,239728,239898,240061,240239,240399,240569,240734,240889,241051,241239,241424,241603,241769,241936,242130,242294,242463,242635,242821,242995,243155,243334,243506,243683,243879,244044,244214,244403,244573,244742,244914,245084,245264,245443,245606,245793,245961,246155,246329,246509,246684,246854,247036,247198,247374,247542,247713,247873,248048,248235,248393,248569,248732,248903,249064,249232,249402,249579,249759,249930,250099,250263,250454,250619,250796,250977,251160,251315,251496,251667,251832,252003,252173,252355,252537,252700,252872,253041,253226,253400,253570,253747,253927,254107,254281,254464,254648,254825,254995,255173,255341,255515,255698,255875,256050,256213,256404,256586,256768,256945,257131,257315,257504,257694,257871,258048,258233,258427,258605,258782,258964,259137,259311,259487,259663,259838,260008,260166,260336,260527,260708,260871,261064,261237,261419,261613,261791,261988,262168,262340,262518,262696,262884,263062,263246,263435,263617,263796,263972,264139,264331,264507,264690,264881,265062,265251,265446,265632,265807,265990,266157,266336,266513,266698,266887,267070,267251,267426,267578,267762,267942,268113,268292,268474,268668,268852,269029,269214,269380,269568,269737,269934,270116,270299,270475,270658,270846,271038,271231,271413,271606,271778,271962,272151,272319,272502,272688,272884,273060,273251,273422,273608,273788,273975,274159,274338,274522,274695,274875,275055,275231,275418,275599,275795,275980,276175,276366,276543,276723,276894,277085,277283,277461,277640,277820,278009,278196,278382,278583,278759,278939,279129,279324,279506,279690,279892,280073,280241,280429,280605,280781,280961,281140,281331,281526,281720,281900,282079,282246,282433,282612,282799,282974,283159,283357,283520,283727,283913,284095,284283,284467,284658,284846,285035,285226,285416,285611,285805,286000,286191,286385,286573,286760,286928,287124,287310,287492,287680,287863,288064,288247,288446,288623,288803,289010,289189,289384,289575,289764,289937,290125,290321,290521,290699,290886,291055,291243,291433,291619,291802,291970,292160,292350,292535,292728,292912,293115,293295,293496,293684,293895,294081,294269,294450,294640,294822,295018,295214,295414,295602,295797,295985]

set_option maxRecDepth 10000 in
def L4 : List ℕ := [296172,296361,296552,296754,296940,297136,297319,297507,297697,297895,298086,298266,298450,298645,298821,299015,299210,299391,299590,299788,299979,300168,300359,300552,300735,300919,301119,301304,301490,301691,301863,302058,302236,302432,302617,302810,303002,303202,303393,303580,303780,303966,304168,304338,304534,304741,304927,305112,305313,305508,305693,305878,306073,306255,306453,306638,306828,307021,307213,307401,307621,307808,307990,308195,308395,308585,308773,308962,309156,309339,309535,309728,309911,310108,310313,310507,310713,310912,311110,311320,311509,311698,311907,312114,312310,312505,312707,312902,313096,313291,313494,313685,313881,314075,314270,314473,314664,314859,315077,315278,315473,315660,315854,316050]

def T4 : List ℕ := L4

def T3 : List ℕ := L3 ++ T4

def T2 : List ℕ := L2 ++ T3

def T1 : List ℕ := L1 ++ T2

def T0 : List ℕ := L0 ++ T1

def table : List ℕ := 0 :: T0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1052672 ds) 0 1052672 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0
      hc0
  have ck1 : chk f (sieveW 1048576 1052672 ds) 1048576 1052672 1448 82062 L1 = true := by decide +kernel
  have g1 : Good f 1449 L1 :=
    chk_sound f _ 1048576 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L1 1448 82062 ck1
      (g0.count_eq (i := 1447) (by decide +kernel) (by decide +kernel))
  have ck2 : chk f (sieveW 2097152 1052672 ds) 2097152 1052672 2048 155681 L2 = true := by decide +kernel
  have g2 : Good f 2049 L2 :=
    chk_sound f _ 2097152 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L2 2048 155681 ck2
      (g1.count_eq (i := 599) (by decide +kernel) (by decide +kernel))
  have ck3 : chk f (sieveW 3145728 1052672 ds) 3145728 1052672 2508 226586 L3 = true := by decide +kernel
  have g3 : Good f 2509 L3 :=
    chk_sound f _ 3145728 1052672 (testBit_sieveW_ds (by norm_num [NMax])) L3 2508 226586 ck3
      (g2.count_eq (i := 459) (by decide +kernel) (by decide +kernel))
  have ck4 : chk f (sieveW 4194304 307198 ds) 4194304 307198 2896 295985 L4 = true := by decide +kernel
  have g4 : Good f 2897 L4 :=
    chk_sound f _ 4194304 307198 (testBit_sieveW_ds (by norm_num [NMax])) L4 2896 295985 ck4
      (g3.count_eq (i := 387) (by decide +kernel) (by decide +kernel))
  have gt4 : Good f 2897 T4 := g4
  have gt3 : Good f 2509 T3 := Good.append g3 gt4 (by decide +kernel)
  have gt2 : Good f 2049 T2 := Good.append g2 gt3 (by decide +kernel)
  have gt1 : Good f 1449 T1 := Good.append g1 gt2 (by decide +kernel)
  have gt0 : Good f 1 T0 := Good.append g0 gt1 (by decide +kernel)
  exact Good.append base0 gt0 rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 3001 := by decide +kernel

theorem b_eq (n : ℕ) (hn : n ≤ 3000) : OeisA262446.b n = table.getD n 0 := by
  rw [← count_f]
  have h := good_table n (by rw [table_length]; omega)
  rwa [zero_add] at h

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => p % 2 ^ w :: unpack w n (p >>> w)

theorem unpack_getD (w n : ℕ) : ∀ p i : ℕ, i < n →
    (unpack w n p).getD i 0 = (p >>> (w * i)) % 2 ^ w := by
  induction n with
  | zero => intro p i hi; omega
  | succ n ih =>
    intro p i hi
    cases i with
    | zero => simp [unpack]
    | succ i =>
      rw [unpack, List.getD_cons_succ, ih (p >>> w) i (by omega)]
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * i) w]

def packedCounts : ℕ := 0x4d2929a39d344326828ccf8e99d8b337ae66944cc699973d32b6e650ccc9559912d31f2e63844c64698b07312e661fb4c332984c73064a606acc01897e8d2fa025edccbceb978532ed725d4bcb9e09723f2e16e5bd24b6e296c4b2d5a65a55cb3e39662d2c98258d2cb0c99601b2bd3657464adce95a2b2b13e55cccaad69543b2a5925450ca7d894e3f2999652cb4a4d29485128d7a51524a1dc942432818a4fcd49eda93c33275824e4e49bea9364f269ee4cd9498f89307f25dde4b5fc960892a8f2522249e5c930c9248d245fe48654900791e8b23a5646e948d1a918cd22e9e4570c8a23912cf222c243f64873290cd1216a6427648431906eb20aca40fb4812e900d51fe9a3f7847e328fafb1f3063e03c7b348f4f11e6be3c7dc78308eef11dade3aff475408e9051cf6a3991c72698e3571c3be382346f8b8ddb31b84636a6c6c918d7c91ac9e3534469a58d1e51a08e33b7c66be8cbef19502323bc63c08c6091893a30ca460d08c05117db62f58c5def8ba61171b62dd5c5ae88b455165ae2c57457f28ae67159ee2adfc55098a89f14e02296ec52178a2bd142be27fa44f4189d0d1377e269644c788976d12bce251a449818919b1207623b6c46b188c13115522245443d2886391096620cdc40e78806f0fdba1f5a43df987a790f2221deac3b23874bb0e67a1c79c383f86f1d0db3e1b06435538691f0cf6a198fc326f863770c41e182d42fa285ddf0b8de16be42cc88581d0ad8e1552429f4852610a1da13dfc271784cb50968a127b42435846ff08afa10ff421428411707f6e0f9241e6e83b53074020e2241b9e835cb068d20cbe418ba8300905d460b53415f282a750528a09f9c133e8250f0472a0888c106081f5b03c1a0727c0da0819cd0308e05b340ab1813e5024ee0445c07cb80e49019d202e0c050b8089d00e5a017240228802ed00312000c3ff647fd3eff7b5fe95bfc757f790fec1dfd323f9af7f1e0fe119fbd43f6fe7ec9efd67dfa77bf4417e728fcb79f916bf17b7e172fc001f7a7bee9e7dbc0fb48df635bebb17d600fa929f4ca3e8d57d064f9e0df3693e61b7cadaf9315f209be3697c570f8801f0a4be09b7bfcef7ccdef413ddd87ba54f71c5ede43db1c7b4f2f670dec86bd8637af70f5c4deb343d5b37aa30f5185e9d63d2fb7a4acf465de879bd04a79f3ef3bade71d3cd90799d0f311de5ce3caf979492f26ade4783c84178f42f1bd9e3273c59e789f8f1119e1ce3c2ed78472f062de064bc02177eccefb0ddf083bd5c77964ef019ddaebbab3773ecee531dc53bb7e376e64eda19dae9bb5337690aecf2dd98fbb276763a4ec441d834bafc375e20eb95dd6cdbacf9758bceaee5d587baa6f7537aea469d4383a7b574e0ee997dd2de3a518748dae8eddd1853a26574382e8451d030b9faf73e08e7959ced7b9d14738cae6f11cd9039a6573376e6449cc36397cb72e1ce5991cade39516728c6e4ef1c989b926172366e444dc83338fc371e26e39c5c6eb38d24718d4e2ef5c58db8a6a71386e2465c439387c870e26e19d9c2e23850d708dce0eedc1863825b70364e0419c02cb7fac6fe16df941beda37d096f8d2deed1bd8337a6a6f364de449bc35377c86ee3cdd999bae1b751a6e8e6dcf41b991372876e3c2dc501b84736fe86de92dba91b6ff36d476d932daff1b5aab6aac6d400da529b45f3681e6cef2d9b3db312b65756c996d90b9b1c1b62de6c442d85e9b065b601c6bf0ed7bb1af22b5d9e6b9fed7149addab5b146b4ecd6711ac933587b6afc2d5cedab4eb55fb6aa96d52d5aa04b536b6a5a6d48c9a8c0b50e06a07cd3e4da778b4e4369b3cd33e5a62934bbc69634d29c9a4e13491e69102d1f79a3a1b469768be8d1529a251b43f9686ced0b11a111b4176681bcd00dd9fcfb3f0567cb0cf6bd9e8bb3c71677b6cece19d48339ee67286ce27d9c02b376b66d84cd8819abe334df66868cce65997c332606637acc45d983c32fd465e64cba59970432d5a6598acb0a595c032adf65476ca67594843286764f96c9c859340325e964a96c92bd9201b23546455cc881190bcb20de64068c7e2d8f73b1e4d63b4ac73e18e29b1bb56360ec69b58cde3192763110c5f918ba8b16b862c1ec55cd8a6bb14366273ac4c018934311c462240c421d87ef30f3e61d3ec382986b330cd661866c2e6d857b30a4e6136ec24a98447307f260ea6c1b058310b0593609d8c112d81d5b030e604dec07458093b00955ffe8bfd517f5dafe165faf6bf35d7e1dafb995f602be9897ce3af9295f112be0017bb72f6d05ec68bd6797a81af4555e770bcc717941af1eb5e280bc29178012ef705ddb8bb8f176c7aecf75d8c4baf0d75952ea9c5d3feba559745f2e8265cf18b9be17331ae5ce5ca66b926971fb2e3625c590b88bd70cd2e0ff5c0aeb7ee96f8aade7a5bbbeb75216e532dc175b6eab6b596d1f2d9ae5b220b61dd6beb2d74d5ad60b58596ac52d4f45a8b6b4f2969972d2885a3f8b453568592d01559f16b3be5672dacdbe59a4eb326965fcacb5d59590b28b564c8ac903590deb1f59639a2c6a258c12b15d56270ac44858770b0c7561492c204582c4b034560192bf9c57e12af9a55ee6abd3757944af0195db92bada57496ae6d55c912b89156ffeadda15b6d2b63e56b5aad4395a3c2b3d95668aacb0559162b19956204ac1cd57e62af4055d6cab88556c22ace3558aaaaf0155912aa92553f4aa5c554722a84f54f6ca9c895340aa5f354aa6a932952152a3a35461ea89dd50f92a16254190a80ed4fd529f1453cf2a77c54eae29cc453870a6e9d4d8d29a90533f8a65d14c712984952f66a5cb54b4f295fc52acaa53694a25293b652644a4a3948ffa917a521e2a419547eda8f4451d54a383946bba8cde5188ea2f054596a8a92513e4a257144692884c50f72a1c91434ca860b50afea13ad4229283c35066ea0a75410428177501d2a01893feb27f454fd929f8dd3ed127d044f8ec9efa13daba7adc4f4949e6fd3c972789d4f0149ddf93b76276654ebc29d52d3a5ca74274e7309cc15393f271f94e2ce9c37d382326fab4de329ba293700a6d764d9e29b14935dfa6b304d5529a84534c7268fd4d0e099f8d33a6266c44cc6e996d532912648e4c80498ded3176262614c3a0985013056a60214bf3497c4d2f4325dfb4bada9735d2e2825bc44b67e96a9d2d12a59a54b230962252bffa57734adbc959612ae5a553b4a9649508529cf253104a5249480d28bfa50f14a0c893f9127aea4eca49c6a936b9268d24c904982292e11257d24a73493c89252d2461a484248f4c91c752349a460a48b06913bd222ea43d44869090b092119a41b24825690265200223f8047dea8f9dd1ef923d74479ea8f1a51df5a3b5d475a48e94d1ce8239394716e8e0cd1bd8a371f46d308d8391abfa34f5468e08cfad19b4a32e2464ac8c6f1189b230b6460588bec11790a2e9345c148b601167a22c66457ce8ad851570a2a60453ba8a5651464a284644f6e89cc11353a262644b32894751247a24054470a88c051141a21fc442d088371102ba1fd543e9687b110f1aa1dae43a58872990e0d21b974360e86a110d03a198e43222862450c032178042df0859b90aec2155a4299e8515909ec2134e425a28492908e12113842160840d907d8a0f2541d4a8386d06ce20d13419248304505ca20b0e415108280904bd208f8410e081fad03b6206e940cce8179d02afa04e9408ee80fe101bea02fe404e4807bd00b0a00d2400ac7ff68ffab9fecc3fca07f748fea89fcd13f8a67ef54fda91fad03f4a87e748fcab1f8d83f0a47df6cfbae1f6d83ecae7d758fab29f4da3e8a87cf28f9a49f2cd3e4987c718f8a99f0d53e0947bf74f7af1eedd3dca87b754f6a61ecd63d8b47af4cf59f9eabf3d48c7a73cf4a79e8df3d0b279f48f3a81e6d13ccac79758f2ab9e4d23c8b678f80f1ba9e2f83c4d67879cf0b69e0ee3c0d477f98efb41deea3bcd8777aceeb81dcf43b90676ff8edc21db083b52a76820ecbc1d9003b10a76038ebc29d70f3ad467585cead21d52f3a962750e8e9de9d3473a59474948e8eb9d1503a1a474194e7f29cf6439dd2739f8e6fa1cd7b399e473200e5ff9cb8b3961672a28e5069c9a039252722a4e4161c7af38e6671b00e3281c5d538aba713ace2329c3f2386fc70c24e1461c21a3832c7047ce0501c02537f546fc80df521be2837b626f50cde639bc4e377986ed4cdd659ba55373c26e5a4dc749b87436fe66ddacdb811b68c36c166d670da949b4b83686a6cf04d99d1b2c2364986c784d8ab1b0e1360dc6bfb4d7c01aefe35d0a6b844d6cd1ad283595a6b0e4d5da1ab36355686a904d4e79a94f351aa6a178d3f31a77234e0069a4cd3189a5b034a7069304d2239a3dc346d268bd8d1451a20d3430a68410d0441a01c33f4467cc4cf5f99e4333b9c67598ce7719c72337e466deccd8319a9433442666b4cc9b198c73309665f5ccbb1996eb32d0665808cac59951a32946650dcc9e219356325d2649d0c8fc191803221864248c81518fb431e7863b3cc73018dec31af86342cc64018c1b3174c62cb4c56118a55313c8625a0c479988893102a61e94c398186ba30c986176cc2b3984fb3091261078c1d6183353057a60930c0ed18165301ee60210c00a97fb12fe725fb30bf2b17de32fae65f3bcbe4297c102f7485ecccbd5b97a4c2f3985e59cbc7f178882f0205de60bb96976ba2ec9a5d77cbab5174f52e9205d0acb9e2973502e5c05c9e8b902171942e2525c2e8b82696fe52dedc5bbfcb74416e102db425b4dcb66796c662d7f85ae44b59416aba2d4a65a788b4ba969042d12e5a0a4b3dc967442cdb25999cb2fb165842ca1859260b214963b92c6a258ba0b13d9620b2c342584ccb061960472bfae57dacaf7c95e842bc30576a8aea215ccc2b8c456fdcadc995b252b57a56938acf49597f2b22e562a4ac1e957cb2aeb655bc4ab3f956152ab5a55514aa721546f2a82054e80a99b152cb2a4be547a8a8c0951102a14a540dca7e514f5929de653a04a70f94db829a9053348a63394bf42972a52cb0a56014a5d293f052638a48b148af2909a51f70a3b61470628d40518c0a2e31455e289f451220a212143c6286ba50bc0a146942252837850568a07d9408e2804c4ff009fac13eec27d0c4f8649edd93d55279da4f2209e0d93bba276ac4ebac9d4313a1e273644e5389c749387b270184debc9ba2936dd26cec4d8309ad2135402699e4d18099fe1339b2665e4cb0c9930931f6263164c49898611305e25ff44be40979892ecd25cc84b81096d092d39259c44b1dc961012bbd256a24abc8954092a1c2536c4a55894799288d2504849ef493a9926f024d1a498cc92e91257124a1e492909220123de2470648c9c91609225b243de486409096120cb240e0480088fd091f4323dc2479ec8f1091dbc23aa6473b08e4191c212378246d688d7a11a942347c467908cbe9191a23160461108bf09177a22e3c45afc8b2f1160822b424551c8a72914802283644ee089b0112fc22530448c888ed1117622230442c8882590fed21f1c43c88876490e6621c24436b086a490ce2219064306885e390b5b215f042a5c851e109d6212ee42464845f9085f2100241e84839f906e420d12418a482e39056820a1a412b8822a903f62074240d0c816b90278204404071480b31010120142400fc7fef8ff7f1fe383fb0c7f308fe061fb583f5307e780fc8f1f85c3ef5c7dc10fb1a1f57a3e99c7d098f9a71f2a83e3d87c490f8381efaa3ddd07b8d0f6bd1ecbc3d7f87ad58f54a1e9d23d2407a158f3d81e6f23cc6079610f26d1e41e3c6d878ad0f0fa1e1383c11877f18ef841de483bb3c77360ee0a1db5c3b55476838ecac1d88e3afc875c68eb371d5b23aa0075148e9d81d3123a4d4746f0e8861d04a39f3073bc8e7191cd783999073048e5b21cab83940c72528e4501c7e638e44719e0e2d91c502388b470f00e1841c2543837c70410e02c1bf9437dd86f898debd1bcd0378046ed60dd511b9f23728c6e2a8dbf91b74a36d2c6d778da981b47e367b46ccb0d93c1b1ce3622c6c1b0d7e21af1a35cd06b690d6731ac48357486abc8d5251a9a0351d46a0e8d3c91a6f634c90696a0d2771a43c3471868ba8d1161a188341b8680d8cfcb19ee033c7067628ce7419c383372c66b70cd1c1998633198660d0cbc9196f032c9065718ca8a1946c3277064c28c934191aa32234641d0c7eb18f3431d38637e0c6a218cae3181c62d78c55d18a24312e0622e0c4091877230d9861890c2c1184d03085060df8c1711823a30320603a0c02117f9a2fdf05f990bedc17d162f8d85ef28bd8a17a7a2f3c05e518bc57177f62ee945da60bb00175522e9705d020b9b3172c42e44c5c600b86d170422df505bbe0b72b16da22da005b160b5e616b342d5245a7c8b4a1168c22d03459da0b368166442cb1459420b232163be2c65458a18b0f21613e2c14058010afb415ed82bc8c57688ae7c15c602b7a456cc8ad53159ee2b2ac56330ac171578a2adf455948aadc155262a92054f98a99c152ae2a430545d0a86a1503c29f3053c28a72a14da829a4053210a5ef14b5a2957852858a4c5148f4290b451f28a38f1468628bf0515d0a26c144322872850bf8a139141d02824c502389ffb13f6c27da04f8d89ecd13cf4278b84ef309dac13ac0274504e6389c7c1385e26f8c4dca89b551360c26ad04d3189a1d133aa266204c9a098ef1313c2612c4c06897c512ee225c784b6e0969b12ca6258484ae38958612a68253c44a528945b1283c24f6c49c68933e125e424ac049358922a123d82467848a6890ff1216e241ac480f08fda11f3823d58478888ebd11cee238a846ee08d9311a98233d8465c88c6f1185422fac45d108b581161222b24454188a3d113f0226a844b08891d111ae2223044228880a10f8421de44399086e910d3e21954430c085d110b30215344284884c410910211204201083ba106ea20cc44179082aa104d22087040e70818b10282203e0405a88074100741ffc03fd507f650fe3c1fb643f4e07e5a0fc301f73c3ec687d4f0fa121f31c3e3c07c390f7ec1eec03db787b360f5f61eaf43d3e07a340f3e01e6ac3cb3879240f1ca1e2743c2d078230efce1de7c3bad877210edc81da843b2d876180ebaa1d6483aa40750c0e9901d21c3a25074060e77c1ce00399f072fb0e5821c9ec391c871fa0e37c1c600389f870fa0e1741c1e0381c86ffa0df7e1bdf8379f06efc0dd701b9f8371d86df60db781b5e8369786cf60d9741b1e0361b86bfd0d7721adc8359906aed0d5561a9b43518869f20d3561a5b83496068f60d16a1a1ec341d068060cf8c19e1033a3067050cd8819a083321066080cb8c1961832a6065150c9ae192883230064270c7d818eb031bb8633a0c60418b183141062480c40a1873c30cd061620c24e183a43055860750c07017fdc2fdc05f7b0be8017c282f6705e950bcb8178742eef85da50badc174d82e7c85cc00b906171282e0605bd40b72416d3c2d8b85adb0b53a169942d14059f00b374166082ca5059110b1ba162742c33058320aff415f082bc00574b0ae2015b6c2b51856620ac62157ec2ae0855830aa8c154342a6a0549b0a8ca1509829f8053bb0a70014d082985052d30a53a149942914051f70a3821464028ad851220a1d6142f42845050530a03c13f9027d284f6a09e5e13bf0276384e9209cb41388c26f584dbb09af81352c268884cdb09950131ac261a04bff0979c12e5425b184b320960412b24254904a5c09462127f024e384993092ac124702474048b3090f0121182407047d708f4c11dc4239e0470d08dba11a9023398464508c181177022d40457308a7e11438226c844a5088ec1110c2208043d90874c10dcc21a004314085b810aa0213b0424a084261079420d5041760828410440206e040af080f01010c200d03fee07f720fe041fa503f1707dd80faf81f4103e5007c500f7e01ee203d9507ac80f4c41e7f83cd20793a0f1a41e1d03c0e077ca0eedc1dc083b51076500ebd81d6883a9d074d80e8f41d07039e1073640e6041caa8391f071ec0e31c1c4e8386a070780e0541bf1837b406f0e0dd601b95836fd06d9e0da6c1b350363f06c1c0d7741ad50357d06aa60d48c1a7b834cc069360d1b81a2103419067d20cf1019cd0336e0667a0cc3c196f032b20650c0c980191703205063b20c6a818bc8314a062380c3dc1864030a1060e60c10c180d02fef05f920be6817b902f4505e2e0bb9c176082e9105cdc0b90c170c02dec05b800b65c16b702d3f05a300b3b4166102c93058ce0b0f8160902beb057800ae5c15b882b45056320abcc156702a9d054e80a930151302a00053aa0a6b014c18295a0526a0a4301470828be0512a0a1a014210281904fea09f4413d38277d04eb209cbc1382826e004d6e09a4013388264c04c3e097d012e5825a904b020956c129b0250a049c809308124e8247c048a8090b41203023e10476e08e3811b4823490464008bd41166022a60450608978111d82216043dc0871010ce8217a042be084d81088020ed041920829410408205b04074080580ff901fd203f5a07e380fb301f4003e3a07bd80f6681eac03d0c079980f2101e2203c02077840edb01d9303ae20753c0e9801d0a039d00730c0e5101c7f038b8071000e0e81bfc037b006ecc0dc681b690369406c940d8101ae60358e06a980d4501a6a0348e0688c0d00019e0033880668c0cbf0195c0327e064880c83818e10317a062800c40818640308c0608c0c04017e902f9605eb00bc88176d02e9605cb40b87816ee02d9805acc0b480166d02c9a058bc0b04815ef02ba2056d40ac88157902ab4054f40a8f014ff029ca0531c0a5481487028d0051340a1a01416027ec04f6409dd8139e026fc04d8c09a3813290261404bc4096b012ba0253a04a0c09350124f0246a0486008fe011dc0238c046a808cb01179022ba044ec088e81101021c80431c085501092020fa0419008230102d0202003fd807ed80fc201f5403e5807bc00f5f01e8803c9c078700ef501db203b10075500e9401cf60397c072280e3101c2e037e806f080dc501b5e0365006bb80d6001a94034d0068c00d02019cc03348065d80ca601922031ec063080c4c018680305c060100bed0179c02ef005d400b93016f602d8c05a680b350163e02c24057980add0159002ac8055080a8c014f002978052380a310143e0281404f9809dc0138e026d004ce00986012e20256804a2809300123602424047a808e001194022d804528088c010f2021a0042c8084a0106a020800404807f700fca01f4003de807aa00f2e01e1803ba0076300ea801d0403968071800e1001bc0036e806cf00d7001a9403498068600cee0199403298064200c64018880308805fc00bde0177002e4005b700b4c0165802c18057600ace0156402a50053900a54014700285004fd009dc013780267804c20095e01280024900480008e401190022a004460086a01094020c8040b007fc00fbc01f1003d60079000ed801d5003a00072400e1c01bb80369006b600d3c01a2003380065200c70018780307005ec00bac016f002d10058800ae40157002a40052c00a28014000276004d40097c012a0024b0047c008d001140021e004260082800ff001f4003ce0077800e9801c90037c006e000d7801a70033c0064c00c48017d002ee005bc00b30015c002a40052400a20013900264004a400910011a002240042c0081800fb001e4003ac0071000dc001b2003340064000c10017a002d00057000a70014200268004a8008e001120020c003f00079000e6001b0003300063000bc00168002a0004f000960011800210003e00076000d800190002f000560009c0012000210003c0006c000c00016000260004000070000c00014000200003000050000800008000080000

def countValue (n : ℕ) : ℕ := (packedCounts >>> (19 * n)) % 524288

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 19 3001 packedCounts := by decide +kernel

theorem b_lookup (n : ℕ) (hn : n ≤ 3000) : OeisA262446.b n = countValue n := by
  rw [b_eq n hn, table_packed, unpack_getD 19 3001 packedCounts n (by omega)]
  rfl

def codes : ℕ := 0xba80f0bad0c3bac0c3bb5048b8e190b9f127bae098bb106fae93c0b7220dba40e8ba90b9b6822dba70c2bab089bad06db69221b8b17fb3f2bab93148b7a1ccba60a2b5c249b89179b8717eba806db9d0e0ba508ab89167b990faba2098ba407cb4b276b60224b63213b9b0ceb721cbb93108b9e098ba304ab4028fb6b1e2b8315fba005cb900ffba102fb9d06eba002fb9b07eb9d05eb900e6b9908bb282cab9808ab272cab7d15eb89106b9905db74186b9a032b50229b691b9b6a1afb93087b76169b97030b7e130b9207ab3b26cb52210b6c190b8b0b7b7e11bb9302fb8d088b8f06db890adb8c08ab8e05cb90031b8d05bb8f032af7330b1d2bbb860a1b88089b840acb8c034b4920bb561d0b78104b800bfb70136b89030b8407ab87047b27280b69155abc3b8b6d136b760ecb8206ab770dbb790c9add359b152b1b3822cb481e8b491dfb7c089b5f168b740d3b720dbb780a0b700e4b7d049b7a06cb7c04ab471d0b750a0b64127b7806bb5a161b7706cb6b0e3b700b5b6510bb78031b5e135b63112b29237b5f128b5f121b75031b4e183b50178b7105bb73030b5813bb71048b2b21ab5c119b1127bb4d172b5712eb6e046b4618eb59119b1625eb630bfb66093b68079b54127b59103b2e1efb6a031b3b1aeb68046b4c149b600abb331cab67030b1c22ab6207bb45161b6502fb2c1ddb4c12faaa388ade2f7b19226b4b128af52a6b331acb570b4b5b086b4c10bb520dab520d1b59086b540b4b58087b2f1a7b38178b2f1a2b5b02eb500bfb5607ab0f22ab4e0c9ae12cab02258b470f4b4c0c9b460f4b480e4b161fcb5206cab8338adf2c3b4e088b52049b4d087b4e07ab4f05ab5102fb4d06bb4f047a8e39aafb24fb2f159b3d0fdb3313ab48088b4509fb4c031b0c1fbb4905bae129ab3013ab23181b44087b22181b35109ae9273aee261b1c196b2a147b0a1e9b350f2af523bb0020faef24eb27146b2f108b41048b28132b4102eae1276b26139b340c5b360b2b3b06bb3e030b3609db3c047adf26eafd1f8ad8283b3a045b1d14bb2c0e0b20133b3606ab2b0d8b3605ab31092b34069b10181b250fab2e09db32069b1a13ab2b0b3b2e086b3105bb0f171b32031afe1c2b18134a74389b2a09391460fac429eb230c8b2e02fa3e400ad026db11141b28079af41d4b19102b1f0c7b2805ab1e0c6b2902eaaf2caaba2a7ae6200b21093ab72aab1310aa83342b0c134b05157b1e091ae1204b140ebaed1cab2005aa64389ac3270b0513fb1b086b06132b1b078b130c9b1d047af418fb0e0ecaeb1b7aec1b2b120b5b1806cabc26fb07109a8e300ad3213a7c330ae21ceb1406bb16048aff123b01116b0f092b1502fadc1d6ade1cdb0e087b12047ad41f0b0c092afd10db0c086ac5226afc10db0809db0e049af811bb0a078b040afb0a068aea167b040a6af1136af8105a77315aa4288ab324fae616ca14404a5436da63343ad51b9aec136b0602ca46388a822e5af80ceb0402eaf50e0af60d7aea12aaf10f8a57352a73306aed106af70b0af70a6aff02eac71d1afb067ac61d1ac91c3aef0d8af40a89c7487adc155ad6172ae7107ae90f1aec0d8a9b268af2092af2086af406aada143ae80e0ad8149af206aac71a1af402e95853c9cd46aae30e9af005ba9326ba9b24eada11bae60bbae20d7aef02fae8090aee02eac9171adc0f7add0e7ae10c6adb0efae6085ae4091ae8058ad4113ae5077ae4078ae802eace12fadd0bb9b8477ac1177adc0b1ade09dad010cae3048ad70cdae105aaa71e0add083aaf1b6ac9128a9c206abd16aab219eadf02ead20cdade02eaaa1bbacc0f6ad8077ad9069a87244a9221ba7a270aaa1adab9159ad8046ad00a6ad802ea612b8aaa19eacd0b0ad3069aca0c5ad4046a3033ba7925eaaf16fab3158ab713bac70c59ae45dab314ca991cdac10e7ab413aacf02fa9b1bbac20cea67283a79244acb047acc030ac7079aca047abb0e7aca030a991acaac145a79230a7a22cab2111ac5058aaa13fabf09ba9f179ab70dda9d17eab010aa931aca9619daa5145abf067aae102abc0849ef3a8a5d276a7521ca9e15daa6126ab20cba74218a8e1a7a8e1a2aa1139aae0d2ab20aea7021ba98162a9e139aa3118a8f189ab802ea871aaaa90dca1532ea6b21faa50eeaad0a5aac0a5aaf084a8c17eab0069aa30e6ab202f9b93feaae067a791ccaaa08fa6d1fba731e2a9e0eeaae02caa9078aac045a751cca8e14da8e147aaa048a48270a8f13baa00b0aa902fa9e0baa9f0b0a980e5aa009ba202e1a751af9bd3d9a741afa202dba312a6aa1056aa302ca601f9a8912ba7718da9e069a5122ba9a090a80150a9f02fa89110a8d0f4a4424ea4c2319ad3e7a2d299a95090a98067a8c0dba8e0cca591efa5f1d6a83110a9802ea5b1dea96047a77150a880daa830faa8f090a4f202a8d099a830eaa890b6a3e23aa92030a2a27da6e165a860b6a8e058a33257a571cba66180a8808ba33250a6916ba810c1a89066a7c0e5a84099a790f5a8309aa40210a571b0a69150a8802da431fca4f1cba112a9a5c18aa7c0b1a82069a7e091a810699314a59fe2d9a6115aa710f4a67131a710eca15288a7f046a79091a7a085a720cba7e02fa6113ca740afa16277a31216a3e1dda7409aa6012fa700b7a5416da6e0c0a680eaa7208da7108ca76043a6c0b7a6e0a3a55151a6e099a61100a70074a5414ba7302da2d1fea2e1faa6b08ea70044a381c7a6e0579e52e4a371c7a6b068a6d046a2f1e1a57113a620b6a6c02da630a2a6b02ea4715fa6a02ea2c1dca5e0bea321bda41174a580e0a6702d9f828ea560e8a530f6a62065a43153a560d89c2322a60066a2b1c2a550d0a43142a5d073a42142a4b10aa41142a4f0e7a1021fa241cfa281b9a530b59e42ada291b0a3b14fa5a043a4c0d7a55082a5308ca58045a41117a55066a151f0a411109c72f0a3c12ba460dda4f08ba4f080a51066a3b11fa480bda201aca5202ea4d072a4e064a49095a4f043a4d054a4e042a3412ba4e02ba400cea4b055a3c0e7a48073a34119a3b0e8a2516ca34112a4308ba47056a2914ba2e12da390d8a3c0be9aa313a420739f322da1918fa370d1a430439f8213a330e9a370c0a3b09aa3a099a3c082a2413aa2911ba3b076a3f02ea340b6a3e02d9b32e09ca29ca16170a39066a1e13fa290f8a2e0c8a38056a16160a1e133a36056a3802ea09197a260f0a3008da31080a17144a220ff92a40c94f3bea210f9a3302fa2f067a30057a1413da2c081a0d15fa260b7a240bea270a19f61c3a260a2a1c0eea2609895a3929b729fa0b14ea2b02da2408ca2904596b363a0b14297933ea1a0d6a160eea26045a04158a1c0b4a22066a2502ca09130a1f0809ee1b5a21059a08129a170bd9f119da110e59673559d3217a130c4a1c0629cd226a1a0719cf21b9f6172a090fca1b043a02123a120ab9c92269fb147a05102a1705799a2b89bc24da1207fa1702d9ee177a080d5a00108a0a0bd9f6141a0b0ab9812f09bc23b9f7130a030de9c321aa10043a0c073a0f0429d01e09de1a39c420b9e01959b8233a0708b9d51bea040a09fd0d5a040959fb0dda0a02d9fb0d5a0902c9e91469fa0d59ef11da050549f70dea0602b94636095d3279eb1239f10fb9c11eb9e812f9762dd97b2cf9fb08b9fe0659f9096a0002b9f60ab9ff02f9ab22b9fd0439712dc9812af9ed0dd9f807398b28a9f20aa9f408a9fa02c9d81529dd1369e90dd9f009f9ec0bc9f702d9da1369e40f49ac2069f007e9ce16d9ec0a09ec0969f20439d01579d41419143a195a2f899e2269e00e79e70a19ea0809892669ba1af99922c9ea0649373449ca1579e30a09eb02c98725f9cc1419b919c9e902c9d011d9e50659cf11d9e604397528a9782819c31569ce1179da0b59e00749df0739e20439dc08c9e005798823c99c1f39ce0f49d30ce9af19b9da0809b51799d907f9a31c69d30b39ce0d59d409f9da0449db02b9ce0c59d30969432f19d70539d10959d50659c01149c50f297824b9c21009cb0b29d502d9ce08a9d20549b71329c50d49b114e9cd07e9cd0729cf05498e1e59aa1699b81139cc06599d19d9a51789c90719ca0639be0d39c707d9b510c9cb02c9bc0d39c30939c80429c902d9a51589af1209831ec99f1729b50ea9c602b94b2a09b70d39bd0949be0899bf0729c20419ab1149b70ba9b80a89bd0729712149bb07f9492939bf02d9ba0729bd0419b10c39bd02c99c1479ab0eb9851b198a19b99715699d1369ae0ba9b209294129694f26a98e1769a70e39252df9b30659721e699414c9981309a20f199f0fe9ac0969a90a89ac08b9961299a50c398717599d0f79ad0579af02f9751bc9ae02c95822699d0e09a409c9ab0419a309b9ab02990031d97e18296f1c09a902c99c0c09a802c9930fc9a406294f22c99a0c093e2629651d89980c09a402b9252a79671c897f1559950c99930d09a004295220c9970a599d05299f02a99b06399d0419522019910c099509299b0439571e79621bb98b0d89900af9870ef9890e19890d999406f9830fd99604099504399602b99305499404397713499402b8bb38593723d94f1e29870b992327697712296019399002d9860a698b06f9830b89880889461f198d02c9800c19820af96615e98309d9790e79810a78bb36d9022bd86d40995918d96f11597f09c9730f497a0c09720f49770d090929b97b0a695717f9810548ed2e29441cd93b1ed98102c96b10197d06195f14296512097907b97d0419740a597d02b96f0c89700bf95017996d0cf97209b97a02c92f1fb97803f96110e97802a90827694d17597107b97405393a1c194f1609650d797006f92d1ec9720409610e696d07c8c032694318891f2139251fe95a1009690879630b696808692b1dc96d02a95211f96c02a91d2089600b791d20496606f93e17a9550f995d0b596406e96207b96505390424b94614196404096502b95a0ac9610618ce2de9620429451319560be95a08f95d06d89c34f8f027695908595b06d9102079241bb8e628a95d02895806f95c02d93d13895b02994c0cf95706282f41b9111f19201b295802b92719092b17e8e52789191c694e08f95502995205395402b94f06e95105394e06e94f06193c10295102b83140591c1a08bd2d49151ba9111c693910293d0e194509d9450929490629361019480608b42dd9311199360f393e0b79031e493d0b988334b9241519320fa94405394007c9410708fa1f694402a9041cc9320e593e07094104390c1a39261239251239330c693908693f02d93907a93e02a93509a93906e9310b393c0299251049300b48f61de8f71da8283e592b0cd9201109360528ad2ba9151499270d493206d8d623c9230ea91c10f93402b8f11d69210e98f81b68fe19d8c12708c825b90e14992d06290616b92808f91013391b0ef92708592c04288430591a0e89190e891a0e192904092a0298e91cd90116591a0cb91e0aa90713e91f0998f81829081338a829490e10a8cb22691e08390e0fd9110e891e06b92103e8bd24a8d32018cc2159100db91709991c05e8f516b91d03f8d61e891a06091906091c02890311091b02c91805291a02b90e0b591407a8f11619030fd8fa12d9150538992928c72038df1a490d09a9030e19120518fc10991302b9100529110408c31ff9060b39070a390d0618fd0e88ff0da8e61648eb14c8e017b8e51648e81508f410f8b421d8c61de8822ae8fe0bb9040779080408da1808e514b8e713b90603e90206a9060278ee1098f40e28fc0998ff07a8f00ef90203f8f50c58f90a38e31319000428fe05390002d8fc05f8fe0408e51148f907a8db1468ed0da8443228c61a28ea0e18f706d8ef0b28f308e8c51998ef0aa8da1308f30788d015e8f10848c119d8e90c38e70ca8f00788642bf8e60c98e20df8f30298e00e68e10df89b2168da1078972208f00288ec0608ed0528e20ba8ea06c8d71018de0d18b21b08eb03f8db0d98eb02a8e804f8e903e8d40fb8e90298e60508e80298dc0b38e008d8c41458db0b389220b8991f382a3228592b08db0998e302a8d90a28e00508b41798e10298cc0f48d809988522288a2118cc0e68da06d8b71578c01298d40978d70788d00b18da03f8d705f8d904087623d8d70518c40f38d00968d20788d306c7f037d8b01568c10f28d205e8bd1058cc0958352dd8951bd8a21848b51288c809f8d102b8b91058d00277e338886125c8b21228ce02a88a1cf8cc03d8871d789a18c85e2598b90e68c705e8c805188a1c08ac1278c20838c703f8ad1168b60de8b50df8c40538b80c08c205d81630189118f88b1a38aa10f89a15e8bd07789a1598be05e87c1d288a19b8ae0dd8bb06b89914f8bb05e8a61048bd02b8b10b08b806b8b60768bb0298731dc89f11b89514a8b704f8b703d8b802888518a8a30f187d1a788f1587f632587b1ab8661f388418188e14e89811a87c19a8ad07586d1d08711c18a908b8af03e87819e8aa0758961098a708b89c0dc8a906a8a806b8ac02882529a89b0d686d1b588d12585a1f689f0a88a60508a703e88912a8a008c8012e78571f58920e98a403f8970be89a0a67b43858a30298900e289909d8920cd89809d80d2ba8551e687715b89d04e88012989d03e89409e89807582127a88f0be89508189a03e8651938950768860e989902886d1698920817e72fe8132928751398880c787911f8930507b53628551b98521c187213887a1078870ae88b0808910298491d888a08085d1868850a787211e8830af86515988d02c81a25f88707587111288706a88903f88a02985718586c12388108a88802b87c0ae8870288740e188602982a2198740da8750cc88105b8740cc87a09d84d1918820278710d388003d86e0e18800298710c587908281124f81b23186c0da87d02b87806987c02887905087a03e87903e87a02783b1b485713a87108887207e84a16f86f0937e52ae81123686f07f87304d85e0f987006987104e87302a85f0e68660b38311bb86c07584f1368630bc8650a386d04e81a20084b14085f0c486d0298241d785f0bc86507d86805a86407e86606780e21685f0a485a0c48640687cf2be7ff23e84513686503c81e1d385d09384313684911784f0ed8580ac8530ca85d07485b08085c07585d05d85f0408540ab85e03d81b1c485c04d85409a85b04e8470f385905c81b1b985408784011084b0cc8231928520887f622a83813083812b8570278361308480c582816d85007682f1498301448460be85302a72a3dc8460b68031ea82a1518420c48460a58410c484808984a06a84d03c7d62658430a480d1b48420a483c0cb8400ac81c16f83b0ca83d0b38410918340eb84108881e15883b0b483e09284602980b1a083d09284303c8440287ff1c582e0f08330ca83d0758370a283809b81416683b0748021ab81814f8280f683e02a82a0e383d02981a13782410183706583b0287a72aa7f31ce7fb1ae80418b8280cf83505a8280c88290c181513382e09183007383502979c2b683105c8300598330288280a183202882809982f04b81e0db8270987f01b17f31a67f818f80415c8210b282c03d80c12d82309a7ea1b880f1188200a18230877f318e80f10d81c0b282703a82405b82603c7ed19a80b11380a11281b0a38100ea8190ab8150c282203d81e06682103c7ca20281f04b7b12497d11e880c0e481e03c79a2818051078180748190697f913b8110ab7f115a8040fb7f21518170598020fb81902781406881604d7a025e7e01908050d681503f81106781403d8070b980f0727ea1557f312a8050b980b0878080998110267fc0e88040b18050a180e03c7ee12a80807d7ed12a7f90e87c11d87d618b7b61f87d518b7fb0c780407c78a2717e214b80207d80604c7f80c77fc0a97e512e7e911a7e512980403c70837d7622c67eb0ff7f90a17ea0ff80004d7c81967d216e7f40af7fa07c7c71927f50a07dc1337f807c7f508f7f80727972277fa04d7f507c7fb0287c21927f407b7e80d37ea0c67c71767f30707542c67dd1097c61727f503c7ea0a87f20587bf1857e10df7cc14b7db0fe7da0fe7e70a87e20c57e60a87ed05a7ee04c7b61947ef0297cc1337de0cc7db0d97e40977e30977e607b7ea03c7eb0277b61807bb16c7e60587e90267d00fe7e80287e00847e70257e007b7e20657c412e7e403b7b815f7e40287ce0ed7d10da7c411f7c91047df04d7e003c7d10c77de04d7db0667df0297c90ed7d20b075128b7c90e778a1ea7cf0b77b713a7d00a87c40f37d804b75b2687961b77ae1557d604d7ac1597c40e17612507d305b7cd08f7cf07b7bf0eb7d00667bf0e57d104d7c10d27d20277a61587ab1427542617d002779f16e7bd0d77a913e7cc04d7b90e37cb04c7b31007cc0277c40857ca03b7c407b7c507173729676022c7881aa7a612e7aa1167b80c37af0f57be08c74b25a7c50297bd0817bf06d78e1807ad0ee7c10397c20257ae0dc7c00397be0497c00257bd0497be03a78b1797b608c7b40957bd0257ac0ca7bc0287611ff77a1ad79a1247a90d17b803c7b90267951347b307074224b79c10b73a25d7b107079f0f07aa0a77a20d87ac08d7a40c47ad07a7ac07a7af05974622f7af04b79c0e37ab06f7961007ac0577671c17a20ae7960f57970ef75f1d579c0ca78015779210079b0c37aa02a7970d67a406f77f14e7a207a7960d079f08d7a10707a503a7950ca79d08d79a09d7a40287960b47a302779c07979d06f75d1b57a003c79e04a7a00287880f379708b77b13179b05679309d79707972524c78a0d67830fa79b0267850e97890d072324976e15579703b79802675a19c79206f76317679305879205779502776d14377810e77f0e378a09575519b7631657800d079102871225c7830b477111878a06f76e12278c04978707a78d02578806578a04c7800a678607078606478804a70c25878108c74d19278604a73f1bf76014272720675d14b76d0f878205873f1b475c14675d13d76f0e07750b378103b74918677908a77d05778002674917e7720b277a06077e0267371b677409377706d77c02477507a77706377109477903a76d0ac7750667640e176a0ba76f08b77603b77007977404b7630d477106377006277402574017174316576f05577202474914477102575d0da7600c773019d75a0e674614475210b74813776c03b76408b76b03b7640827680577580d37610927590c776208275b0b27620787510e976504973017b7630577620567630497510d776402774f0dd7520cb73515675f05675f04976003973514e7371466f621d7580827530a175906e74c0cc7590637460e974f0af74d0b774f0a87450e375407673a11774e0a075107e75802673a10d74b0a974b0a17500747470b775105f7480a974d07f72f12f73d0e87301267460aa70b1b271618c6e821874f03a6e821573310974608a74e02671d16274d02874905674b03a7221447420907281247330ed7430767490266ff1ba71516d7330db73d09871416974602572810c74106170f17473a0987340bc7430257370a07420257380907410267310bd73a07572410272a0e170f15c72310272f0b673906072110373c0257240ed73407f71712973307f73506073803972e09a7320777300807340557340487350376b42556bc24171810871f0e372a09072d0767250af73103a7220bc72709870a13670d1286b224a6e81b172409872c04771e0bc72d02372806072c02572109a72904770a11a7150e172406c7270497140dc7260497150d07270276f316a70511f7210637250277190a072303771e06c7220396e71877190916f514e70a0ec6ff11d71907e6da1a871f02470b0d471906b71209f71409068c27471a0486a42386c71d771307f71407670f0977130756ed1486ff0f57130607160386e715871206070e07e71006971005e71204770e06a7120376f311370709f6862676e31546f70f66ff0c87010b570c05670608870c0486ed11770b0487000a670b0396d81676fa0c86fb0bb70705570506070902570604870802570007d7070256d615a6fe0866c01a56c319b6da1426dd1366f60ad6ff05e6f40b36fb07f69c2056f40ac6ea0e36eb0de6ee0c66ff0236e60ee6ec0cd6e70e36f508669e1f06a31e26e90cb6fa0376e70d16ea0be6f505f6f90276f107b6f70356f007b6f70226bd17b6da1026f30456f50236ec0856f10536e90956f30256ee05e6ef05366126d6ab1a76e40a46eb06a6a21bd6a31ba5c138c5df35d6e10a56e70746a919d6d40ed6ea0366eb0256e50696e605d6d80c66e60536841ff6e405f6ca1056cc0fb6a91886c810a6e20556e40396dc0856e40246e20386e30276d60a36df0536c60fc6d90856bc1266dc05e6c110a6cc0cf6901be6a118763f28867c1f56a217c6ac1576cc0b66cf0a26ad14c6b412f6c50d66c90bd68a1bd6a815769f1756d20676c90a96d60236cb0936d403669f16a6a315b6592356b01216cd0686ce05d6cc0686cd05e6ce0446d00236b90e26cd0456ca05e6cd0376691fc6c10a46991636c408666f1e66ca0386c108d6c606068b1896b60d263926469715b6232926a810f68419669d13b6ba09c6c30465d23236162a56af0d56b20c45ce3266a51046b808d6bf0476bf0386c00246a60f16be0386bc0476be0246b209c6b905f65a1f36ac0bd6a10f56ab0bd6b307c6b60606921316b60556b30696b505367f1726aa0a96681b96a40c96a20ce6ae0796ad07b6b20455fc2b464e1fa6ad0686b10356a90846b102369c0d56a20b06950f66af0266aa05d6ad03867a15f6960e663a21a69d0b66910f36a705d6a605e6a705269b0b16a605467d13f6a306867814f6a702367714f69e0836970b069b0946a20466a303869c07b6a302469d0686a10366531b669808c64c1c868b0d86381fc67e11469906969c04769905f69c03969109969c02567c10a69805367f0f769a02368c0a66980376591866870c066216367d0f166c13969106466b13969006567710068f0656761006830ba6860a068d06667b0dd6840a76371d46481a266a12467e0c068906568c04455a37a61721f66a11766e10568904368b02368804468a0236720e368902266013166511c65515766312064e16c68205d67c08968205168105068402267c0796820366611116680f064417c67a07a64816b67a07165712f65b11e67309967c0445c72a75d72876670d666d0b466f09f67805264e13e6670ca63519264415f6640d066a0ac66e08967702365710767503666a09866b0916710516730366650ac6660a56501146650a566708f66a0786171cf6491295fb2156171cc6570e06600ac64712466905b6560da66408062e17a6500f365f09766a0226291846690235fb20362818466206766603562618465c09063514c65f07065e06f66204563214f6560a564d0d46610356500bd65a07665b06565c05b5e721d62e14f64e0b765d03465209765706f63b10e6540806341286391126440d964f09761019e65605264a0aa65504f63910065007765205b6560246500646530425f01ea64d0776420bd64908f5ec1ef62e11b64b06e64c06562912762f10e60719964a06564906564b05064905b64c03663b0bc64905062b10963d0aa63e09d6410876370c264704364604264802263c09564305b6340c363f07763909d6400666310c96320c36280f263f05b5dd1ea63709560616e6290e36220ff6230fb6320a363906d63d03563e02362f0ab63a04e63a04263b0346250d963705b6260ce63406f6220dd6300886270bd6380236250c363405160414e6250bd5ca1f760c12b62f0666320436220bb6330226140fe62c06e6160ef6220af60b11a62f0366160e562807762a05a62c04161d0b462408762109462a04560d0fc6140db5bf1f561e09a57029b6081086150c56280235bf1ed5dc19e60510860c0e859424b60211161c07c61f0625f31456130b35d21ac61a07c6180846210215e81625f413761707d61a06361d03461e0215c81ba5f013b5cf1a361706360b0b261804d6180416190345fd0f36100855ef12b6040ca60e0856120655f410e60d0845ff0d56010ca6050ac60b0836000c46120335fe0ca6070916010b260708a5e812660d04c5e612a60b0575f20f35ff0ae60209360a04d5852325dd1415e910e5fe0a260008d60406d5de1325fe0955e41165e610e5e111e5f70b45fc08e60304f5e41095f10cc5f60a86020435f60a15f80945e010d5f609b5fc0655fd05b5ad1b15e60e952a2c457922d5c216c5db11058b1ff5ed0b35f606b5f80585f307d5f506b5ef0945f60585f00865f107e5f405a5f504e5f00765f305a54827c57b2135ed07e5f30445b716e5d210b5d90e65f20345d90e15f20225a01a85e80845831f15da0d25ec04e5ef0225d60db5e70735b21665ed0215e606b5eb0355e804c5e90405d20db5e10825a81785ae1655722045e007b58d1bf59a19b5cd0e15e10615741f85d50b05d10c25e00585c50f95cb0dc5d20b15d30ab5de04e5e10225dd04f5df03557f1ce5db0585d50825dd0345db0415dc03455921f5891ab5b012c5d307a5bb0fc5ce0985d00835d20735bd0eb5d60415821b05d50405ba0ef5cd0845cd07c5ce0745ae1195c50ac5c70995d30225b90e15ce0595c50995ca0745cc0595cf0345c707b5ce0335a91135b70d65ab1075cb0415c407c5ca0425b10e45cb0215252615392395c604d5c70405c30625c504e5ba09e5c00735b909e5c006a5b70a35be0715c104c5c40235bd0695c203159c1155ae0c55be04b5c10225bf0315c00205481ff5ad0ba5bc0425bd0355b009d5b507b5951185b706057d1695ad0a25a30d35a50c95921185ac09c5990f75b80215ab0955b702153221a5931085ac0805b005f5921035980e95a00bd5ad0685aa0785ae05652c21b53b1fa5a906f5b001f5ab0565ad04057f1365881145861185ad02057515058f0ee58a10059b0ac59f08d5a903056817057314d5880fc5980ad57314657d1235a00685a602159e0705a204c59709b5a402259d0685a30215910b259e05559d0555a101f5870dc5a002159a05f59e03258f0a759408759805f59b03f58d0a75940785920805950685850c958e09559704059803257f0dc58b09c58c08e5970225820c458c08758a08f58d07956912556d1165830ae59004b55e1435730f558a07258f04058b06058e04058209c58d04058408858b04c55215958109558308158a04154d1635890415311ae58307157b0a058405f58604058703257e08058702258404058602257d07758403255812557e06857b07757c06f56e0bf57a07657608b58003157e03f57f03156e0af5700a454c13a5660d35640d757706556a0b557b0324e223a54913a54a1335680b557703d57902054414054713655d0db56d08455b0e156d07e5540fa5650aa56f05f5740205570e557302256907f56c0674ed20e51e19c56a06756c05456d03e56f02156706f56c03e56b03f56d02055d0a356c02156008b56406e55e09056008456306556803255d08956802056602f56702055a09056601e54f0c85540ae55c07556005456004a56203251318f54d0c44ed1e955e04855409055f02f5500a25530905470cd55507d55308455d02155208455c02153411055b0224fd1b250a1905341085430c853310855305c54b09155006d54809e54b08b4872904e31e352812255401f55103d55203154a07655202154907655101e51f13454d04b5400a454d04054905e54c03f4fb19454706554407454a03e54406c5450645380b25490325290f354902153f07c54504751812b51b12154503054601e5240f854005f54303254402053908354104053b06d54202252b0c654102051e0fb53e03d50b13a5250d851910653b04853606c53706453805253b02f53207c53a03051211153a01e53405c53505346c2864ea18752d08353603152e07453602052709b53105252e06553303152c06d53103d53003d53202152d05352f03c5190cb52707b52c04952f01f52d03252e0214ff12552507452b02f52c01f5200895250645190ac52a0225070f85210735240535280205170a652701d52105c52602152303e5250204e914e5140a651e05c5220314f31274f512051d05251f03d51a0655200224fb0ff51f02051208d51c03d51706351c03051904851c02151804751a02f4e813051a01f5090a451901e5010c851206350a09251701f50909350c08050609e51402f4c31894fa0d54a51ce5020aa4f60de50d05a5060865100304e411b5080724bb1904fe0aa4ee0ee4f40d54f20d950108d50a03b50b02e4ad1a84df11b50803e50a01f4fe0885090224f40b950603b50404750503b4f00c34f30b44f30af4fb0814c814e5000534fe05b50103d4fe05250003d4f90724fd0523f42d444a2544fb0514ff0204e50cf4ef09d4fa0474fc02f4e50c64f60624f80474fb01e4b41684b51654e90a34f802f4b41624c21394d90e44f20594db0d74ee0704f303c4f402f4e00b84f10464ce1004e60924b41504be1324e80794f101d4eb05b4f00224cb0fc4ec0464e706b4ee01f48c1ab4a11774eb02f4ec01e4e30724eb0204e10794e70474e50504e901e4e20624e50464df0714e503b4a51574ce0ca4e10514e402e4d509d4e00514bc1044d509749e15f4d807e4bc0fd4d00a84d90684dc04f4d80694db0504ab12c4c00e14d80584d904f40e27149d1504d50624db01f4d306a4d60504d50514d703c4b80e94d50474d602e4d701f4b10fc4b40f04d303d4d50204c70914d10474a411e4ca0774c209f4d003c4b10e84d10204b00e84b50d34a61084cd0394c407c4cd02c4c008d4c805849e11a4c50694c20754c70514c10744c50584b10c64c50504c006c4c702e4af0c64c701f48714d4a60e648115a4bd06c44b1d64ac0c54c00434c301c4c00394c201d4ae0af4ba0684a20e04be03b4a00e44b109546c17f47c1554911124980fa4b60604bb02f4ab09f4ad09447316249210446418548a11c4a60a94aa0933cc2924b10604721594781494a70944b501f49a0ce4a00b34861154b00474ad0574b003c4681654a906d4ad0444b00204a706d4ab04d4ad02b4ae01d44b1a14ab0394950c04a605f4a306e4ab01e4a206f4aa01b43b1bb4a20694920bc4a50464a10614a40464a20504a601d49808e4a502049a07b4a203b49808249c06749d05749f0464920984980744830d849109849806649e02d48c0a849905646213c47e0e048d09949904549a02d49b01d49704549a01e4830ba49007448909849106648c0824940444850a249403945d13248e06649203a49401e48d05f48f04d47a0c348608748408c48a06648508149001d48c04648e02d47c0a748c03c46b0ea48c03048107f48b02d48a02b48b01c47d08b48604d48007348206548504448801d48006548404446d0c647d07347609648005548104248401d47d05d48004347708048102c47209647d04d47906647c04f47607347706c47407947706545e0db47307944912047207943f13a4790384181984540f546d0854760434570e247404c46609f47304d47005d47601d45d0be46808946907d46e05e3d82054031b446b06447102d46508446607e4660774670703b223b42515e3d81fb3fe1b34570b346606245f08846605b4480e946704a46902946a01d45e07c46802a40619546404d46602d46701d46005c46601e43b10144f0b544b0c245907c46004246202c43211445309243610445906943210e46001c45407d45c0424450c245a04a44a0a84560634440be45c01e41415445b01b43d0d244f07e43f0c745405543b0d244b08945105c45701b44609a45601e44e06445204344c06a44f0544350d64380ca44209945102c44e04345101d4360c643e0a23f518041213844905444e01d42f0d544407044008344804b43b09844b01d3c31da44107044802c44901d44205b44702c42d0c544701d40b13141211d41311741c0fb3f815d44302c43608844004343707d43c05a43109843d04a4210d842e0a143905b43e02a42f09243d02a42e09242f08d4290a742e08d43406443903a4370434380384300704360424110f24250a542a08843304b41b0c74200b242708c4320424160d243104142708142907642707b43201c42408742f03742607542d0413e51544110d141b0a441c09f4140be42b03941c09542107b42406242b01e42206742803642802a42901d42006742801a41609a41f06742304042502b3cd1743d715c41907a41e05a40e0ab4200404080c042201d41d04941f0363e512b3f410041b04941f01a40e09441307a3f30f941805140f08541605a41206d41704a40809d40d08441106741504a3d414240d0793eb0ff41006041403641601c3b51823d912d3731f939d1b03f70c840707e40607e40d0513f00da41002c40108e40f02b40407840c03e40506c40b0403ff08940b0373f40b840c01a3cb1373db10b40007340703f3db10440006d40702b40801c3f908940602a40204840303f40402b40501d3a71793c113e34e2133a81753f807440201b3f00993fc0523fc0493fd0403fc03f3fd0353fb0403fe01b3e20c33ef0893da0dc3e60ae3ae1533f50593de0c63df0c23e40a93f006c3d40e23ed0783f30483f602a3e60913f10503f203f3f402b3f00483f30293ed0563f30193ec0583f201c3e40823e90643da0ad3f001a3ea0503ef01b3ec0363ed0293d20c03e50653c00fb3da09c38d1773dc08c3e40563e90273e603f3e90193d609b3e702b3bc0f73cd0bd3e502a3e601c3e30353e501b3df0503e401a3dd0583e10373df03f3e102b3ae10c3d30863591c13d20863871683ab10f3d30763d80563c30bc3d605d3d80463db02b3ce0813d10703d60453d703c3d205c3d603c3b10e73ba0c93d20503d30483c708c3d20483781703c80823d103f3d401b37b1653cc05e3cf03e3d102a3c507c3d00283be0993cd03f3ce02b3cf01c36019137b15939c1053c00813cb0283cc01a3be0803ca0293b709c3c902b3c205f3c901d3b60963c40463c10573c50353bf05c3c40333c10463c50183b707e3ba06e3c202c3c301d3ba0613c10293c00263c10193b50723bf0273af08b3be02736c1543bc0323b70543bd01b39a0d43b903d3ab08d3ba0293b504c3b803338011838510b3ae06c3af06638210d3a50953ae0613b005437a11d3920d83b103d3b401c3af0433b20283b00313b201939b0a83ae03b39c0a03ae03239f08e3af01839f08a3a60633990a03a008039c08e3aa03538c0c939d08438b0c939d07f39a0883a30543a304c3a60313a10553a70183601363a601a39807f39f0563a302a3a401d3940883a301a38d0a339d04f3880b23920882e020733617f3790dd39706239805439b03d39804b39a03a38f07d39206d39704539903239206139504c39603d3970353760d039603334315139701c34a13f38d06738b06c39501a39203339401a38f04539103436a0e338806d3790ab38507736e0cf3730be38805a38f01a38c03238e01b33c14938007b38b02638c01736c0c536f0ba38106638803337808d37d07536a0c138503c35f0e137708836f0a638204336e0a638302f33414534f10437f04238103137c05238201b37c04a38002737805e37e03037506b37a04a36d08e37805237c02837d01a36f07b37505a37903137a02737504c37902636d07637703136a0813770273750343760283570c33580bf32a13834a0e736707a36e05230b17336507f36706f37003236606f36c04a3530ba36d03a3420ec35a09c36406a36904b36206f36d01a35809835b08b2ed19736803a3370fc35509c35e06f3670303660323680193650323670193490b935a0733490b536501935d05836401835b05d36301a35c05136201936002836101c35b04835e03135c03935e02735b03835e01a3141303400b835306235405c35a02435b01735703a35a01835703235802734808634c07335503235602735303a35502734707c34c06234807235004134707234d0502f515734906233a0a233b09e34c04034f02334307334d0313330b134b03934904134c02534505734605030d11531c0ef34604334902734802734901a33509234304a30a11230e1082851ee3230cb33d05d34203a33d05634203031c0d733b05c32e09534102533606c33d0423240b333b04933c03a33d03133605b33e0183220af33d01933604f3380413180ca3190c733703933a01a33702f33901932509132907f3160c432608832d06133601831c0a93200992ea12b3000f932c05533103032f0383320193180a833002532905532d03832705b32f0173150a932805030c0c332306732903932c01932903032a0253230553250493020d430f0ab32005b32603030a0b531d06732204132601932004832501b2ed0fd32003f31b05c3220253210263220193040b43100872fa0cf31f02531506831b04330e08331605c2ff0b63110702fe0b630809331803831b01930409a31a01831304e31404730907e30d06a31104e31204730907430a06f30d05931501931103731401630208530507930507430d0462fe08d3000852ea0cc30a04e30606130805530c03030e01930704f30d0182fa08830206430006930a02630404d30a0192a814e2ff0632f20962fe0633020453070192fb0673010452b91252e90ab2ea0a42f30823020233030182e80a42ff0362d80d33010192f90522fe02e2ef07e2ff0172f40622f70532e908e2f704c2db0bb2de0b12f30572f80372e00a42ec0762f70302f80252db0ae2ec06c2f502d2f60242ec0622f60162d90ab2ec05d2e20862f30232f20242f30172ed0462f20182ee0372f10182ef0232f00162ed02f2ee0252dc0862ec02f2d80922e903e2e70442ea02d2d90862eb0172e20562ea0162ad0ff2e702d2df05c2e403e29d11d2de05c2b10ef2b80dd2de0512e50182dd0512df0442db0572df03d2df0362e002d2d60682da0532d50682d805829b10f2dd02e2b00dc2d60582da0382dd0182d70462da02f2d902f2db0192b30c92bb0b12be0a42d005b2b70b72c20922d40362d70182141ca2ba0a72961022a70d928e11029f0eb2cc04f2d30162a70d12a90cc27f1282c20762bc08b2c20722741382960f42aa0be2c106e2a80c02c80432bd0772cb02229d0d92c703d2980e32c30502b60882c90192781222a80b12c303c2c70172aa0a52c402d2c103c2c40242bb05b2c10352a00ba2c102b2c002d2c20162ad08a2b60662be02e2c00182b10732b904a2ae07a2b00722a20a12b80432ae0712ba02d2b30552bb01629e0a42af0642b30492b901629f09a2b602d2b60242b70172b00492b60182ad0532b103c2af0422b10352b00342b30162a90572af03429f0802a20742a904b2ad0322a60572af01629d07c2ad02122217a27e0d72a205e2a60472a404e2a504829a0782a703229807d2a603329707d2a70222940852a502d2a402e2a50242790cf2a00432830b12a401729c04d2a301729905829d04129705d29e03328e07f29d03429306729d02c28d07b29904229903b29b02c28a07e29006628d06f28f06629404829802b28d06629304829403b29801629403429502c24b10f2640da29004029402228f03f29302128307629003227a09327d08929002029101528b03f28e02a27c08228007328306228804627a08228a0322590db28c01628902928b01327708228504227508528404227108f27408527308527707622013a2680a426909e26b09826f08727e04728003428301728002b28201527905127c04027007427805026c07f27e02126808927505527505027a03227405027c01427803127902a26608327304b26707b2760311ec16c26009026008d26707426e05027303226f04527103927003927202a26805e27102a27002a27102126206f26406726a04526f02026d02926f01426a03926d02125608c2690392370da2420c126205426a02126404426902126105026403e25707625f05526004b26602226103f26502126401f26501525e0452630202430a625107b24b08b25e03922c0d826101725c03825e02a25d02a25e02125d02125e01525803d25a0322340b925205825902925a02225005925901f24c06524e05c25204425403924b06225004b25203825303224e04925302925103125301f25102925301324306c24406924206c24c03e24f01e25001523608d2460532050fc24903e24504f24c02024803724c01423d06724205224005724603824603124901523507924303c23208023906723e04c24502022e08524501423f03b24202623506624002f22609523f02f2400212410162160b923a04123206223c02e23a03623e0152180ad23704123105a23205623304c23703623901f23a01423005123901420c0bd22108623303623701422c0552320362100ac22d04b2320282340162000cc22905422b04623201422306622a0461f90d41fb0d020c0a622a03b22205e22e01222b02822d01520e09922c01422105622902722005622a01422602f22702721d05a2250301fe0b420d08d2220372230301e20e920b08c21c04b22401321406822102921306821e03621705421a0461fc0a620209721b03521e01e1f10bb20109420907921504921a02721c01321503f21a01f1f10b120c06320607520a0671fc09021602520f04a21303421103a21501c20905c21003b18415119513d1a61261c01001f708d20a04a1ee0a220f02720c03320e02520904020b03320504f20a03420704120d01520504520703b1f40811f907120702f20a0142050352070281fc05a2080141f606c1f806620203320501d20202e20501420102d2040121fc04420201f1fb0441fe0331fa04420001d1fb0392000131b20f11dc09f1fa0351fe0141f90331fb0261d909f1e80761f802e1fa01f1b00eb1e307f1f40381f70241d80971f60251f00431f50241f302d1f60131f30261f50131d30991f00331e00721f10251c40b51ce09f1b80cb1e20641e90441f00141d10901ef0121e504c1ee0131ec01e1ed0131e40481ec0141d60761e503d1e403d1e702c1e602c1e70251e502b1e80121e601d1e70131e302c1e501c1c90891e30251ce0781e20251b60b01cc07b1de0321e101b1dd0321de02c1da03d1df01e1d903c1db0311d803c1da0311d10561d80371d204f1d603c1da01d1db0131c307a1d104a1d004a1d20411ac0ad1ca05d1d20371d50241d20321d501d1bd07c1d50131d00311d20241960cc1c80521c70521ca0451cf0231d001c1ad0981bc0701c80401cf0111bc06a1ce0111c703c1cc01d1b20811c00551c20491cb0111c80241c901d1bb05c1c801c1b20751c00441ba0581c30301c501a1c60121840d01b50621ba04d1c00311a508b1b904d1c101d1c20131bf0231c001b1bc0301bd02919909c1bd02314d1111bd01b19f0891a20821ad05f1b70351b403e1b80281ac05b1b40391b60291b801a1af0481b80101af0441b601c1b40231b60121970881b50121b002f1b301c1a10681af0301a70501ad0361750c41ab03a1a30561aa03a1aa0361ae01d1ad01d1ae01318609b1ac01c19d05c1a404319c05c1a603519e0521a70291a50301a602a1a30341a40301a003e1a502419c04a19e0421a20281a50121930611a301818d0701a300e19a0421a101c19704919904118b06d18f06219d02219f01119404919e01119204d19d01118b06118c05e19802719b01019204119a01119104219901115c0bd18805e19203419502214b0d41630ae19003519103018805118c04117c07119102318c03819201218604c18d02e18704419001018105618e01a17c06218304b18404418d01117b05f18503b18902218b01017207318901b17905d18901316d07a17b05218402718502018202d18302717b04717d03f17a04818102817b03f17f02d17704b18101a17e02618101017804017f01a17b02c17c02616a06617703b15908b16207817802e17c01015f07a17b01117702817901b17403217602817402c17801116f03d17402616f03917302616904c17301f16c03d17301716704c16b03d16b03917201016b03516e02613f0a215a06915507316404916b02616e01115606b16304515a05d16703016503316702b16901a16a01016103d16203916003c16303014f06d15e04015a04a16401f16102b16500e15205d15f03015d03316301115b03715e02a14a06a15f01e15e01f15f01714806a15f00f15a02a15d01815104a15d00e15403c15702f15403815b00f14007115801f14e04815900e15701a15801115302b15501f14c04415600f14b04415500f13507b15401015101f15201714305314b03814f02115001a14205014c02b14c02514e01814c01f14e00f14603714b01f14503614a01d14901f14b00f12708013506213206714901114601d14800d13904f14003713c04113f03712707514401800000000000013504e13904114001f14200f13803e14100f13204e13803a13304813a02d13204713e00e13104713204413b01813c00f12e04a13004413403213901713801713900f11c06f12206113103113601712e03813600e11d06612205912b03b13400f12005912504a12704112a03712f01d13100e12b02b12d02211606711c05912803012902b12702f12802c12802812c00e12702712802310607c11b04e11006612103812502112701612601512700c11b04211f03511005c11804812002912102411f02912201811005511f02410506b12100f11004f11d02311104911603a0f807d11403d11802a11a02011a01a11c00d10805511103c10d04610f04011701d11900f1060531170160f607311302610904511302111102511500e10e02e11102011002011300d11001b11101510c02b11100f10a02e10c02610503c10f00e10c01c10d01610a02010c0150f705910004210203810901b10701f1090140f40580f705210701410800c10402010501c10102a10501610002a1010250fb03810201b0df0741000220fe0261010160fe0210ff01b0f70380ff0150d307f0ff00c0fc01c0fe00e0f50330f702d0000000000000f801f0fb00c0f90150fa00c0f50240f80150f70150f800c0ee0360f102b0f002a0f50130e20500e60460e00520f101e0f001e0f20130e50410f200c0ed0240f00140ce06c0de04d0eb0250ef00d0eb0210ed0150e40350e602e0e901e0ea01a0ae0900e801e0d704d0e80170d50500db0410e30270e40230e501a0e700d0e401a0e600d0e201e0e500c0e101e0e400d0e10190e300c0e00190e200c0ce04d0e100c0df0130e000c0d203e0de0130dd0120de00c0d30360da01d0d502d0d901e0cc0440ce03f0d10340d60230a50800be05b0d60190d800c0d10290d50180cf02d0d10260b20670d30180c703e0cd02d0c703b0cb0300d10130d200b0ce01e0d100d0cf0130d000c0bd0480be0450ab0660c702c0ae05f0c20370ac0600c00380c90170ca0120be0380c80170bc03b0c202b0b60460c70130c50170c700c0bf0290c40180b10490c00220b80380bc02d0c20110c300b0b70350c00140bb0260c000f0ba0270bf0110a70510b003f0b50300bc0180b90200bb0170b60260bb0110b50260ba0120b00320b80170af0310b900b0b401e0b800b0b60110b700b0ac0310ae02c0af0250b30150a403f0af0220b001b0b10160b10120b200b0a902d0ab0270a902a0ac01f0ad0170af00a0ad0130ae00d0ac0100ad00b0a70210ac00909a04009b03e0a80150aa00b0a30230a402009504209c0340a301d0a60100a10210a501109e0270a101d0a10190a30100a001a0a300a0a10100a200a09d01e09e01a09902809c01e09902409a02109d01209e00b09a01a09b01609502509a01509601f09a01008e03109a00a09701409900b08f02909102409102209201e09201b09600909101c09301407704e08e02208f01b09101406b05a09200908c01e08e01807504a08d01708303108c01708502a08e00a08a01808b01408801c08a01408801908b00b08601b08801408401e08900908102408501808301b08700908500f08600908400f08500a08201408400908001708201007e01a08200a07f01208100807f00e08000906f03507702407901d07b01607801c07b01207801907c00807801607b00907701607900f07800c07900807700d07800706703407700907001e07500e07400f07500a05b04007400906d01e07300906f01507200806502b06802506f00e07000806901e06b01906901b06a01806801b06901806a01106c00606402006801606701506900d06601506701206101f06201d06301706600d05f01e06500c05f01c06201406300d06400706101106300906100c06200805e01306100705f00c06000705c01305f00805a01605d00c05a01305b01005801605b00c04003b04603405900c05a00705800c05900805600f05800704e02105101b04303004c02205400c05500805101305400705101005200c04e01405000f04a01b04d01404e00e05000704a01604b01304a01304e00504801704901404801504c00604401b04900f04701204801004800c04900703a02504800804600904700504400e04600604101304400b03b01d04400704200b04300703901c04100904000a04100403b01503e00e03b01203e00a03c00d03d00a03601803a00f03b00a03c00603601403b00603401603601203800a03900603600d03800602f01803600a03400c03500a00000000000003001003400502b01703000e03000d03200803000803100402b01202c01002d00b02f00302801402c00c02b00b02d00502301702601302700f02b00502800b02900802800802900402101402700802500a02700402400a02600502400702500402100d02400402100b02300501c01102000a01f00902100501e00801f00601b00d01f00401d00701e00301900d01d00501a00901c00401301101b00301700a01a00401800601900301600801800301500801600601400801600400f00d01500300000000000001200601300301000701200300e00801000500d00800f00500b00900e00500c00600d00500b00600c00400b00400c00200900600a005000000000000008003009002007003008002006003007002005003006002000000000000003002004001000000000000
def pairCode (n : ℕ) := (codes >>> (48 * (n-4))) % 281474976710656
def k (n : ℕ) := pairCode n % 4096
def m (n : ℕ) := (pairCode n >>> 12) % 4096
def r (n : ℕ) := (pairCode n >>> 24) % 4096
def s (n : ℕ) := pairCode n >>> 36
open OeisA262446
def checkTwo (n : ℕ) : Bool :=
  decide (n ∈ singletons) ||
    decide (0 < k n ∧ k n < m n ∧ m n < n ∧ 0 < r n ∧ r n < s n ∧ s n < n ∧
      k n < r n ∧ countValue n = countValue (k n) + countValue (m n) ∧
      countValue n = countValue (r n) + countValue (s n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem twoCert : (List.range' 4 2997).all checkTwo = true := by decide +kernel
open Finset
theorem not_one (n : ℕ) (hn : 3 < n) (hu : n ≤ 3000) (h : n ∉ singletons) : 2 ≤ a n := by
  have hc := List.all_eq_true.mp twoCert n (by rw [List.mem_range']; exact ⟨n-4, by omega, by omega⟩)
  simp only [checkTwo, Bool.or_eq_true, decide_eq_true_eq, h, false_or] at hc
  obtain ⟨hk, hkm, hm, hr, hrs, hs, hkr, h₁, h₂⟩ := hc
  rw [← b_lookup n hu, ← b_lookup (k n) (by omega), ← b_lookup (m n) (by omega)] at h₁
  rw [← b_lookup n hu, ← b_lookup (r n) (by omega), ← b_lookup (s n) (by omega)] at h₂
  let f := fun i => ((Ico (i+1) n).filter (fun j => b n = b i + b j)).card
  have hsub : ({k n, r n} : Finset ℕ) ⊆ Ico 1 n := by
    intro i hi
    simp at hi
    rw [mem_Ico]
    omega
  have hleft : 0 < f (k n) :=
    card_pos.mpr ⟨m n, mem_filter.mpr ⟨mem_Ico.mpr ⟨hkm, hm⟩, h₁⟩⟩
  have hright : 0 < f (r n) :=
    card_pos.mpr ⟨s n, mem_filter.mpr ⟨mem_Ico.mpr ⟨hrs, hs⟩, h₂⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub (by intros; omega))
  rw [sum_insert (by simpa using hkr.ne), sum_singleton]
  omega
end A262446Certificate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bf6e5b29d4083161e47677d25499497c136347c/proofs/OeisA262446.conjecture_2.R1.H1.lean#L4-L96 (via LTS Wiki)
open Finset

namespace A262446Finite

private def table : Array ℕ := #[0, 1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 19, 22, 24,
  27, 30, 33, 36, 39, 43, 47, 50, 54, 59, 62, 66, 70, 75,
  79, 84, 90, 94, 99, 102, 108, 115, 121, 126, 131, 137, 142, 149,
  154, 161, 167, 174, 180, 189, 193, 200, 205, 217, 220, 226, 235, 242,
  251, 259, 267, 274, 282, 290, 297, 306, 313, 324, 329, 338, 348, 358,
  367, 375, 381, 393, 403, 414, 423, 431, 440, 446, 457, 467, 478, 487,
  500, 510, 522, 531, 542, 552, 564, 574, 587, 596, 607, 618, 630, 640,
  650, 662, 676, 686, 697, 708, 721, 734, 747, 758, 775, 783, 796, 809,
  824, 836, 847, 859, 873, 887, 903, 914, 928, 938, 950, 968, 982, 994,
  1007, 1022, 1035, 1049, 1061, 1077, 1094, 1108, 1124, 1138, 1152, 1170, 1184, 1199,
  1218, 1231, 1246, 1262, 1277, 1290, 1308, 1322, 1337, 1354, 1369, 1383, 1398, 1411,
  1430, 1446, 1463, 1480, 1500, 1519, 1532, 1553, 1570, 1586, 1602, 1619, 1637, 1655,
  1670, 1683, 1701, 1720, 1743, 1757, 1776, 1800, 1816, 1837, 1857, 1876, 1891, 1908,
  1926, 1943, 1962, 1981, 2000, 2021, 2039, 2057, 2080, 2101, 2122, 2137, 2152, 2169,
  2188, 2213, 2230, 2250, 2272, 2293, 2313, 2331, 2352, 2373, 2394, 2417, 2438, 2460,
  2484, 2503, 2524, 2547, 2565, 2591, 2609, 2631, 2654, 2680, 2700, 2721, 2738, 2760,
  2781, 2803, 2825, 2847, 2869, 2893, 2915, 2939, 2963, 2984, 3004, 3022, 3053, 3074,
  3095, 3124, 3148, 3169, 3195, 3217, 3238, 3259, 3282, 3302, 3330, 3352, 3380, 3402,
  3424, 3447, 3476, 3503, 3525, 3553, 3578, 3607, 3633, 3653, 3679, 3707, 3732, 3754,
  3780, 3801, 3829, 3854, 3879, 3908, 3935, 3960, 3990, 4010, 4034, 4059, 4086, 4112,
  4141, 4166, 4196, 4221, 4242, 4266, 4295, 4324, 4353, 4381, 4411, 4445, 4473, 4502,
  4522, 4550, 4572, 4604, 4632, 4661, 4687, 4714, 4739, 4765, 4794, 4822, 4849, 4874,
  4905, 4935, 4963, 4990, 5022, 5051, 5081, 5110, 5142, 5172, 5197, 5224, 5255, 5289,
  5319, 5349, 5375, 5406]

private def cut (i : ℕ) : ℕ := Nat.triangular i + 2

private def fastPrime (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p

private instance (p : ℕ) : Decidable (fastPrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ p.minFac = p))

private def step (i : ℕ) : ℕ := ((Ico (cut i) (cut (i + 1))).filter fastPrime).card

private theorem b_succ (i : ℕ) : OeisA262446.b (i + 1) = OeisA262446.b i + step i := by
  unfold OeisA262446.b Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  change ((range (cut (i + 1))).filter Nat.Prime).card =
    ((range (cut i)).filter Nat.Prime).card + step i
  have hstep : cut i ≤ cut (i + 1) := by
    have hh := Nat.div_le_div_right (c := 2)
      (Nat.mul_le_mul (Nat.le_succ i) (Nat.le_succ (i + 1)))
    exact Nat.add_le_add_right hh 2
  have hUnion : range (cut i) ∪ Ico (cut i) (cut (i + 1)) = range (cut (i + 1)) := by
    ext x
    simp only [mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint ((range (cut i)).filter Nat.Prime)
      ((Ico (cut i) (cut (i + 1))).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h hx
    have h1 := mem_range.mp (mem_filter.mp h).1
    have h2 := (mem_Ico.mp (mem_filter.mp hx).1).1
    omega
  rw [← hUnion, filter_union, card_union_of_disjoint hd]
  congr 1
  exact congrArg Finset.card (filter_congr fun n _ => Nat.prime_def_minFac)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem step_cert : ∀ i : Fin 325, table[i.val + 1]! = table[i.val]! + step i.val := by
  decide +kernel

private theorem table_eq (i : ℕ) (hi : i ≤ 325) : OeisA262446.b i = table[i]! := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [b_succ, ih (by omega)]
    exact (step_cert ⟨i, by omega⟩).symm

private def count (n : ℕ) : ℕ :=
  ∑ k ∈ Ico 1 n, ((Ico (k + 1) n).filter (fun m => table[n]! = table[k]! + table[m]!)).card

private theorem a_eq (n : ℕ) (hn : n ≤ 325) : OeisA262446.a n = count n := by
  unfold OeisA262446.a count
  apply sum_congr rfl
  intro k hk
  rw [table_eq n hn, table_eq k (by have := (mem_Ico.mp hk).2; omega)]
  exact congrArg Finset.card (filter_congr fun m hm => by
    rw [table_eq m (by have := (mem_Ico.mp hm).2; omega)])

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem ones (n : ℕ) (hn : n ∈ ({4, 6, 11, 21, 54, 253, 325} : Finset ℕ)) :
    OeisA262446.a n = 1 := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [a_eq _ (by decide)]; decide +kernel

end A262446Finite


open OeisA262446
theorem prefixRange (n : ℕ) (hn : 3 < n) (hu : n ≤ 3000) : a n = 1 ↔ n ∈ singletons := by
  refine ⟨fun h => ?_, A262446Finite.ones n⟩
  by_contra he
  have := A262446Certificate.not_one n hn hu he
  omega

theorem OMA.solution : OMA.R_OeisA262446_conjecture_2_R2.H1 := prefixRange
