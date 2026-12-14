import OMAReductions.R_oeis_a252486_R1_H2_R1
import Mathlib
/-!
Extend the bitset construction of @sashaMSU (proof of oeis-a252486.R1.H1).
Move the seed to [9939378,15999999] for 20 summands, leaving 43 extensions.
The endpoints below have seven significant decimal digits or fewer.
-/
namespace SixthRange
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L5-L6 (via LTS Wiki)
def Represents (k x : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ k ∧ (l.map (· ^ 6)).sum = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L8-L10 (via LTS Wiki)
private theorem relax {k x : ℕ} (h : Represents k x) : Represents (k + 1) x := by
  obtain ⟨l, hp, hl, hs⟩ := h
  exact ⟨l, hp, hl.trans (Nat.le_succ k), hs⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L12-L20 (via LTS Wiki)
private theorem prepend {k x a : ℕ} (ha : 0 < a) (hle : a ^ 6 ≤ x)
    (h : Represents k (x - a ^ 6)) : Represents (k + 1) x := by
  obtain ⟨l, hp, hl, hs⟩ := h
  refine ⟨a :: l, ?_, Nat.succ_le_succ hl, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ha
    · exact hp z hm
  · simpa only [List.map_cons, List.sum_cons, hs] using Nat.add_sub_of_le hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L23-L25 (via LTS Wiki)
private def shifts (bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | a :: as => (bits <<< a ^ 6) ||| shifts bits as

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L27-L39 (via LTS Wiki)
private theorem shifts_sound (bits x : ℕ) (as : List ℕ)
    (h : (shifts bits as).testBit x = true) :
    bits.testBit x = true ∨ ∃ a ∈ as, a ^ 6 ≤ x ∧ bits.testBit (x - a ^ 6) = true := by
  induction as with
  | nil => exact Or.inl h
  | cons a as ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hs⟩ | htail
    · exact Or.inr ⟨a, List.mem_cons_self, hle, hs⟩
    · rcases ih htail with ho | ⟨b, hm, hle, hs⟩
      · exact Or.inl ho
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hm, hle, hs⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L41-L43 (via LTS Wiki)
private def sums : ℕ → ℕ
  | 0 => 1
  | k + 1 => shifts (sums k) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] % 2 ^ 16000000

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L45-L61 (via LTS Wiki)
private theorem sums_sound (k x : ℕ) (h : (sums k).testBit x = true) : Represents k x := by
  induction k generalizing x with
  | zero =>
    change (2 ^ 0 : ℕ).testBit x = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst x
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    simp only [sums, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
    rcases shifts_sound _ _ _ h.2 with ho | ⟨a, ha, hle, hs⟩
    · exact relax (ih x ho)
    · have hp : 0 < a := by
        by_contra! hn
        have hz : a = 0 := by omega
        subst a
        simp at ha
      exact prepend hp hle (ih _ hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L63-L67 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem seed_bits :
    (sums 20 >>> 9939378) % 2 ^ 6060622 = 2 ^ 6060622 - 1 := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L69-L70 (via LTS Wiki)
private def Covers (width k : ℕ) : Prop :=
  ∀ x : ℕ, 9939378 ≤ x → x ≤ 9939378 + width → Represents k x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L72-L78 (via LTS Wiki)
private theorem seed : Covers 6060621 20 := by
  intro x hlo hhi
  have hb := congrArg (fun s : ℕ => s.testBit (x - 9939378)) seed_bits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hb
  have hlt : x - 9939378 < 6060622 := by omega
  apply sums_sound 20
  simpa only [hlt, decide_true, Bool.true_and, Nat.add_sub_of_le hlo] using hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L80-L80 (via LTS Wiki)
private def increment (a : ℕ) : ℕ := 6 * a ^ 5 + 15 * a ^ 4 + 20 * a ^ 3 + 15 * a ^ 2 + 6 * a + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L82-L84 (via LTS Wiki)
private theorem sixth_succ (a : ℕ) : (a + 1) ^ 6 = a ^ 6 + increment a := by
  unfold increment
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L86-L89 (via LTS Wiki)
private theorem increment_mono : Monotone increment := by
  intro a b h
  unfold increment
  gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L92-L114 (via LTS Wiki)
private theorem extend {w k a : ℕ} (hc : Covers w k)
    (hgap : a ^ 6 ≤ (a - 1) ^ 6 + w + 1) : Covers (w + a ^ 6) (k + 1) := by
  have subcover (i : ℕ) (hi : i ≤ a) : Covers (w + i ^ 6) (k + 1) := by
    induction i with
    | zero =>
      intro x hlo hhi
      exact relax (hc x hlo (by simpa using hhi))
    | succ i ih =>
      intro x hlo hhi
      by_cases hsmall : x ≤ 9939378 + (w + i ^ 6)
      · exact ih (by omega) x hlo hsmall
      have hpos : 0 < a := by omega
      have ha : a = a - 1 + 1 := by omega
      have ha_pow : a ^ 6 = (a - 1) ^ 6 + increment (a - 1) := by
        conv_lhs => rw [ha]
        exact sixth_succ (a - 1)
      have hstep := increment_mono (show i ≤ a - 1 by omega)
      rw [ha_pow] at hgap
      have hx : 9939378 + (i + 1) ^ 6 ≤ x := by
        rw [sixth_succ]
        omega
      exact prepend (a := i + 1) (by omega) (by omega) (hc _ (by omega) (by omega))
  exact subcover a le_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L116-L118 (via LTS Wiki)
private def growth (w : ℕ) : List ℕ → ℕ
  | [] => w
  | a :: as => growth (w + a ^ 6) as

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L120-L122 (via LTS Wiki)
private def valid (w : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => decide (a ^ 6 ≤ (a - 1) ^ 6 + w + 1) && valid (w + a ^ 6) as

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/oeis-a252486.R1.H1.lean#L124-L131 (via LTS Wiki)
private theorem grow (as : List ℕ) (w k : ℕ) (hv : valid w as = true)
    (hc : Covers w k) : Covers (growth w as) (k + as.length) := by
  induction as generalizing w k with
  | nil => simpa [growth] using hc
  | cons a as ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simpa [growth, Nat.add_right_comm, Nat.add_assoc] using
      ih (w + a ^ 6) (k + 1) hv.2 (extend hc hv.1)


private def points : List ℕ :=
  ([(16, 0), (21, 0), (28, 0), (40, 0), (60, 0), (97, 0), (171, 0), (336, 0), (754, 0), (1986, 0), (6342, 0), (25534, 0), (135810, 0), (1009001, 0), (1119541, 1), (2010100, 2), (6430295, 3), (4113834, 5), (6045968, 7), (2410620, 10), (3183642, 13), (1769615, 17), (5518541, 21), (1363197, 27), (4034968, 33), (2351678, 41), (4898049, 50), (7454139, 61), (1955450, 75), (2476656, 91), (5212050, 110), (8031192, 133), (5371625, 161), (1319764, 195), (1545130, 235), (1866928, 283), (9326588, 340), (1614496, 410), (1967950, 493), (9935428, 592), (4375157, 712), (1635167, 856), (3166972, 1028)] : List (ℕ × ℕ)).map fun z => z.1*10^z.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certification :
    valid 6060621 points = true ∧ 20 + points.length ≤ 63 ∧
      10^6207 ≤ 9939378 + growth 6060621 points := by decide +kernel

theorem interval (x : ℕ) (hlo : 9939378 ≤ x) (hhi : x ≤ 10^6207) : Represents 63 x := by
  obtain ⟨l,hp,hl,hs⟩ :=
    grow points 6060621 20 certification.1 seed x hlo (hhi.trans certification.2.2)
  exact ⟨l,hp,hl.trans certification.2.1,hs⟩

end SixthRange


namespace SixthRange

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem lower_bits :
    (sums 53 >>> 704) % 2^9938674 = 2^9938674-1 := by decide +kernel

theorem all63 (x : ℕ) (hlo : 704 ≤ x) (hhi : x ≤ 10^6207) : Represents 63 x := by
  by_cases hx : 9939378 ≤ x
  · exact interval x hx hhi
  have hb := congrArg (fun s : ℕ => s.testBit (x-704)) lower_bits
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at hb
  have hlt : x-704 < 9938674 := by omega
  have h : Represents 53 x := sums_sound 53 x (by
    simpa only [hlt,decide_true,Bool.true_and,Nat.add_sub_of_le hlo] using hb)
  obtain ⟨l,hp,hl,hs⟩ := h
  exact ⟨l,hp,by omega,hs⟩

lemma count64 (l : List ℕ) (hp : ∀ a ∈ l, 0 < a) (hs : (l.map (· ^ 6)).sum ≤ 703) :
    ∃ z, z ≤ l.length ∧ (l.map (· ^ 6)).sum = l.length+63*z := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons] at hs ⊢
    obtain ⟨z,hz,he⟩ := ih (fun b h => hp b (List.mem_cons_of_mem _ h)) (by omega)
    have ha := hp a (by simp)
    have ha2 : a ≤ 2 := by
      by_contra! h
      have := Nat.pow_le_pow_left (by omega : 3 ≤ a) 6
      omega
    rw [List.length_cons]
    interval_cases a
    · exact ⟨z,by omega,by omega⟩
    · exact ⟨z+1,by omega,by omega⟩

theorem sharp : ¬ Represents 72 703 := by
  rintro ⟨l,hp,hl,hs⟩
  obtain ⟨z,hz,he⟩ := count64 l hp hs.le
  omega

end SixthRange

theorem OMA.solution : OMA.R_oeis_a252486_R1_H2_R1.H1 := SixthRange.all63

