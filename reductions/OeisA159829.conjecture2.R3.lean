import FormalConjectures.OEIS.«159829»
import Mathlib

/-! A weak prime-power mass criterion for Krug's shifted sums.

Put N = 2^(2j). In a row with n at most N, every value is at most
2^((2j+2)k). H1 counts high exponents by their base and exponent.
H2 is a separate large-sieve estimate for the bounded exponents.
For each fixed e from 2 through 2k one can sieve m modulo primes q
equal to one modulo e below the square root of N. Away from the
divisors of n^k+1, the character sum bound for x^k+n^k+1 leaves
at most q/e + O_k(sqrt q) permitted residues. The classical large
sieve then predicts the scale sqrt N times log N used here.

The outstanding H3 asks for von Mangoldt mass exceeding an arbitrarily
large constant times sqrt N times log squared N in a single large row.
All prime powers contribute. No asymptotic formula or uniform lower
bound across rows is required. -/

namespace OMA.R_OeisA159829_conjecture2_R3
open Finset ArithmeticFunction
open scoped Classical

lemma height {k n m j : ℕ} (hk : 3 ≤ k)
    (hn : n ≤ 2^(2*j)) (hm : m ≤ 2^(2*j)) :
    n^k + m^k + 1 ≤ 2^((2*j+2)*k) := by
  rw [pow_mul,pow_add,mul_pow]
  have h4 : 4 ≤ (2^2 : ℕ)^k :=
    le_trans (by decide : 4 ≤ (2^2 : ℕ)^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hl := Nat.one_le_pow k (2^(2*j)) (by positivity)
  have he := Nat.mul_le_mul_left ((2^(2*j))^k) h4
  have ha := Nat.pow_le_pow_left hn k
  have hb := Nat.pow_le_pow_left hm k
  omega

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ j n : ℕ, n ≤ 2^(2*j) →
    ((Icc 1 (2^(2*j))).filter (fun m => ∃ a e : ℕ, 2 ≤ a ∧ 2*k < e ∧
        a^e = n^k + m^k + 1)).card ≤ 4*k*(j+1)*2^j

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C J : ℕ, ∀ j n : ℕ, J ≤ j → n ≤ 2^(2*j) →
    ((Icc 1 (2^(2*j))).filter (fun m => ∃ a e : ℕ, 2 ≤ a ∧ 2 ≤ e ∧ e ≤ 2*k ∧
        a^e = n^k + m^k + 1)).card ≤ C*(j+1)*2^j

def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ C B : ℕ, ∃ j n : ℕ, B ≤ j ∧ B < n ∧ n ≤ 2^(2*j) ∧
    ((C*(j+1)*2^j : ℕ) : ℝ) * Real.log (2^((2*j+2)*k)) <
      ∑ m ∈ Icc 1 (2^(2*j)), vonMangoldt (n^k + m^k + 1)


theorem main : H1 → H2 → H3 → type_of% @OeisA159829.conjecture2 := by
  intro hi lo mass k hk
  obtain ⟨C,J,small⟩ := lo k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨j,n,hj,hn,hu,hl⟩ := mass k hk (4*k+C) (max B J)
  let s := Icc 1 (2^(2*j) : ℕ)
  let w := fun m : ℕ => vonMangoldt (n^k + m^k + 1)
  let hits := s.filter (fun m => 0 < w m)
  have hot : (4*k+C)*(j+1)*2^j < hits.card := by
    by_contra! h
    let L : ℝ := Real.log (2^((2*j+2)*k))
    have hL : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have hsum : ∑ m ∈ hits, w m = ∑ m ∈ s, w m :=
      sum_filter_of_ne (fun m _ hne => lt_of_le_of_ne vonMangoldt_nonneg (Ne.symm hne))
    apply hl.not_ge
    change ∑ m ∈ s, w m ≤ _ * L
    rw [← hsum]
    calc
      _ ≤ hits.card • L := by
        apply sum_le_card_nsmul
        intro m hm
        have hle := (mem_Icc.mp (mem_filter.mp hm).1).2
        refine vonMangoldt_le_log.trans (Real.log_le_log (by positivity) ?_)
        exact_mod_cast height hk hu hle
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL
  let u := s.filter (fun m => ∃ a e : ℕ, 2 ≤ a ∧ 2*k < e ∧ a^e = n^k + m^k + 1)
  let v := s.filter (fun m => ∃ a e : ℕ, 2 ≤ a ∧ 2 ≤ e ∧ e ≤ 2*k ∧ a^e = n^k + m^k + 1)
  have few : (u ∪ v).card < hits.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rw [add_mul,add_mul] at hot
    exact lt_of_le_of_lt (Nat.add_le_add (hi k hk j n hu)
      (small j n (by omega) hu)) hot
  have nsub : ¬ hits ⊆ u ∪ v := fun h => few.not_ge (card_le_card h)
  obtain ⟨m,hm,hm'⟩ := Finset.not_subset.mp nsub
  obtain ⟨hms,hpos⟩ := mem_filter.mp hm
  obtain ⟨p,e,hp,he,hpe⟩ := vonMangoldt_pos_iff.mp hpos
  have hpp := Nat.prime_iff.mpr hp
  have he1 : e = 1 := by
    by_contra hne
    apply hm'
    rw [mem_union]
    by_cases h : 2*k < e
    · exact Or.inl (mem_filter.mpr ⟨hms,p,e,hpp.two_le,h,hpe⟩)
    · exact Or.inr (mem_filter.mpr ⟨hms,p,e,hpp.two_le,by omega,by omega,hpe⟩)
  rw [he1,pow_one] at hpe
  have hle : n ≤ n^k := Nat.le_self_pow (by omega) _
  exact ⟨p,⟨n,m,by omega,(mem_Icc.mp hms).1,hpp,hpe⟩,by omega⟩

end OMA.R_OeisA159829_conjecture2_R3
