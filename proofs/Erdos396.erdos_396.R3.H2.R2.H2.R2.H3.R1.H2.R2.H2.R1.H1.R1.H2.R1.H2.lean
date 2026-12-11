import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The small-prime tail in Erdős problem 396

Legendre's formula and T! <= T^T give the elementary bound
sum (log p / p) <= 2 log T over primes up to T. For j = log_p T,
log T <= (j+1) log p. The digit factor decays as (2/3)^(j-1),
so the extra factor j+1 is absorbed into (8/9)^(j-1). This gives
an explicit bound on the full finite sum for all T >= 2.

The 1975 paper of Erdős, Graham, Ruzsa, and Straus uses an analogous
small-prime tail in Theorem 2. This proof uses only a factorial bound
for the logarithmic weights. Credit to @Satoshi-Kusumoto for the parent.
-/

namespace Erdos396SmallPrimes
open Finset

theorem realDivUpper {a T : ℕ} (ha : 0 < a) : ((T/a:ℕ):ℝ) ≤ (T:ℝ)/(a:ℝ) := by
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  apply (le_div_iff₀ haR).2
  exact_mod_cast Nat.div_mul_le_self T a

private theorem floorLower {a T : ℕ} (ha : 0 < a) (hat : a ≤ T) :
    (T:ℝ) ≤ 2*(a:ℝ)*(T/a:ℕ) := by
  have hq : 1 ≤ T/a := Nat.div_pos hat ha
  have hdiv : T < a*(T/a+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hmod := Nat.mod_add_div T a
    have hl := Nat.mod_lt T ha
    omega
  have hm := Nat.mul_le_mul_left a (show T/a+1 ≤ 2*(T/a) by omega)
  have hh : T ≤ a*(2*(T/a)) := hdiv.le.trans hm
  have hc : (T:ℝ) ≤ a*(2*(T/a:ℕ)) := by exact_mod_cast hh
  linarith

private theorem floorFactorization {p T : ℕ} (hp : p.Prime) (hpt : p ≤ T) :
    T/p ≤ T.factorial.factorization p := by
  have hi : 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpt)
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
  have hmem : 1 ∈ Ico 1 (Nat.log p T + 1) := by simp [Nat.lt_succ_of_le hi]
  simpa only [pow_one] using
    (single_le_sum (f:=fun i => T/p^i) (fun _ _ => Nat.zero_le _) hmem)

theorem sumLogOverPrime (s : Finset ℕ) {T : ℕ} (hT : 0 < T)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ T) :
    (∑ p ∈ s, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log (T:ℝ) := by
  let f (p : ℕ) : ℝ := ((T.factorial.factorization p:ℕ):ℝ)*Real.log (p:ℝ)
  have hsupp : s ⊆ T.factorial.factorization.support := by
    intro p hp
    obtain ⟨hprime,hpt⟩ := hs p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hprime, Nat.dvd_factorial (Nat.Prime.pos hprime) hpt, T.factorial_ne_zero⟩
  have hsum : (∑ p ∈ s, f p) ≤ Real.log (T.factorial:ℝ) := by
    rw [show (T.factorial:ℝ) = ((T.factorial:ℕ):ℝ) by rfl, Real.log_nat_eq_sum_factorization]
    exact sum_le_sum_of_subset_of_nonneg hsupp (fun p hp _ => by
      have hprime := (Nat.mem_primeFactors.mp (by simpa using hp)).1
      have hpl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      exact mul_nonneg (by positivity) hpl)
  have hfact : Real.log (T.factorial:ℝ) ≤ (T:ℝ)*Real.log (T:ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast T.factorial_le_pow)
  have hTreal : (0:ℝ) < T := by exact_mod_cast hT
  refine le_of_mul_le_mul_left ?_ hTreal
  calc
    (T:ℝ) * (∑ p ∈ s, Real.log (p:ℝ)/(p:ℝ)) =
        ∑ p ∈ s, (T:ℝ) * (Real.log (p:ℝ)/(p:ℝ)) := mul_sum ..
    _ ≤ ∑ p ∈ s, 2*f p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime,hpt⟩ := hs p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hpl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      have hf := floorLower hprime.pos hpt
      have hf' : (T:ℝ)/(p:ℝ) ≤ 2*(T/p:ℕ) := by
        apply (div_le_iff₀ hp0).2
        linarith
      have hfp : ((T/p:ℕ):ℝ) ≤ T.factorial.factorization p := by
        exact_mod_cast floorFactorization hprime hpt
      calc
        _ = ((T:ℝ)/(p:ℝ))*Real.log (p:ℝ) := by ring
        _ ≤ (2*(T/p:ℕ))*Real.log (p:ℝ) := mul_le_mul_of_nonneg_right hf' hpl
        _ ≤ _ := by
          unfold f
          nlinarith [mul_le_mul_of_nonneg_right hfp hpl]
    _ = 2 * ∑ p ∈ s, f p := (mul_sum ..).symm
    _ ≤ 2 * ((T:ℝ)*Real.log (T:ℝ)) := mul_le_mul_of_nonneg_left (hsum.trans hfact) (by norm_num)
    _ = _ := by ring

end Erdos396SmallPrimes

namespace Erdos396SmallPrimes
open Finset Filter
open scoped Topology

private theorem polynomialGeometric (e : ℕ) : (e:ℝ)+3 ≤ 3*(4/3:ℝ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    push_cast
    have he : 0 ≤ (e:ℝ) := by positivity
    linarith

private theorem logWeight {T p L : ℕ} (hT : 1 < T) (hp : 2 < p) (hL : 2 ≤ L)
    (hpt : p^L ≤ T) :
    (2/3:ℝ)^(Nat.log p T-1)*Real.log (T:ℝ) ≤
      3*(8/9:ℝ)^(L-1)*Real.log (p:ℝ) := by
  let j := Nat.log p T
  let e := j-1
  have hlj : L ≤ j := Nat.le_log_of_pow_le (by omega) hpt
  have hlogP : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have heL : L-1 ≤ e := Nat.sub_le_sub_right hlj _
  have hlog : Real.log (T:ℝ) ≤ ((e:ℝ)+2)*Real.log (p:ℝ) := by
    have hpow : T < p^(j+1) := Nat.lt_pow_succ_log_self (by omega) T
    have hle : Real.log (T:ℝ) ≤ Real.log ((p:ℝ)^(j+1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow.le)
    rw [Real.log_pow] at hle
    have he : ((j+1:ℕ):ℝ) = (e:ℝ)+2 := by
      have hh : j+1 = e+2 := by dsimp [e]; omega
      exact_mod_cast hh
    rwa [he] at hle
  change (2/3:ℝ)^e*Real.log (T:ℝ) ≤ _
  calc
    _ ≤ (2/3:ℝ)^e*(((e:ℝ)+2)*Real.log (p:ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (2/3:ℝ)^e*((3*(4/3:ℝ)^e)*Real.log (p:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((by linarith : (e:ℝ)+2 ≤ (e:ℝ)+3).trans
          (polynomialGeometric e)) hlogP) (by positivity)
    _ = 3*(8/9:ℝ)^e*Real.log (p:ℝ) := by
      rw [show (8/9:ℝ) = (2/3)*(4/3) by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num : (8/9:ℝ) ≤ 1) heL
      gcongr

theorem digitWeight (k : ℕ) {T p L : ℕ} (hT : 1 < T) (hp : 2 < p) (hL : 2 ≤ L)
    (hpt : p^L ≤ T) :
    (((T/p^Nat.log p T+1)*((k+1)*((p+1)/2)^(Nat.log p T-1)):ℕ):ℝ)*Real.log (T:ℝ) ≤
      6*(T:ℝ)*((k:ℝ)+1)*(8/9:ℝ)^(L-1)*(Real.log (p:ℝ)/(p:ℝ)) := by
  let j := Nat.log p T
  let e := j-1
  have hj : L ≤ j := Nat.le_log_of_pow_le (by omega) hpt
  have hc : p^j ≤ T := Nat.pow_log_le_self _ (by omega)
  have hp0 : 0 < p := by omega
  have hpR : (0:ℝ) < p := by exact_mod_cast hp0
  have hlogT : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg (by exact_mod_cast hT.le)
  have hdiv : ((T/p^j:ℕ):ℝ)+1 ≤ 2*((T:ℝ)/(p:ℝ)^j) := by
    have hupper : ((T/p^j:ℕ):ℝ) ≤ (T:ℝ)/(p:ℝ)^j := by
      simpa only [Nat.cast_pow] using (realDivUpper (T:=T) (pow_pos hp0 j))
    have hlower : 1 ≤ (T:ℝ)/(p:ℝ)^j :=
      (one_le_div (by positivity)).2 (by exact_mod_cast hc)
    linarith
  have hbase : ((((p+1)/2):ℕ):ℝ) ≤ (2/3:ℝ)*(p:ℝ) := by
    have hh := realDivUpper (T:=p+1) (a:=2) (by decide)
    push_cast at hh
    have hpr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    linarith
  have hpower : (p:ℝ)^j = (p:ℝ)^e*(p:ℝ) := by
    rw [← pow_succ, show e+1=j by dsimp [e]; omega]
  push_cast
  change (((T/p^j:ℕ):ℝ)+1)*(((k:ℝ)+1)*((((p+1)/2):ℕ):ℝ)^e)*Real.log (T:ℝ) ≤ _
  calc
    _ ≤ (2*((T:ℝ)/(p:ℝ)^j))*(((k:ℝ)+1)*((2/3:ℝ)*(p:ℝ))^e)*Real.log (T:ℝ) := by
      gcongr
    _ = (2*(T:ℝ)*((k:ℝ)+1)/(p:ℝ))*((2/3:ℝ)^e*Real.log (T:ℝ)) := by
      rw [hpower, mul_pow]
      field_simp
    _ ≤ (2*(T:ℝ)*((k:ℝ)+1)/(p:ℝ))*(3*(8/9:ℝ)^(L-1)*Real.log (p:ℝ)) :=
      mul_le_mul_of_nonneg_left (logWeight hT hp hL hpt) (by positivity)
    _ = _ := by ring

theorem chooseDepth (k D : ℕ) : ∃ L ≥ 2,
    (D:ℝ)*(12*((k:ℝ)+1)*(8/9:ℝ)^(L-1)) ≤ 1 := by
  let c : ℝ := (D:ℝ)*(12*((k:ℝ)+1))
  have ht : Tendsto (fun n : ℕ => c*(8/9:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9)
        (by norm_num : (8/9:ℝ) < 1)).const_mul c
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  refine ⟨max N 1 + 1, by omega, ?_⟩
  have hh := (hN (max N 1) (le_max_left _ _)).le
  simpa only [Nat.add_sub_cancel, c, mul_assoc] using hh

end Erdos396SmallPrimes

namespace Erdos396SmallPrimes
open Finset

theorem tailBound (k : ℕ) {T L : ℕ} (hT : 1 < T) (hL : 2 ≤ L) :
    ((∑ p ∈ (range (T+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p^L ≤ T),
      (T/p^Nat.log p T+1)*((k+1)*((p+1)/2)^(Nat.log p T-1)) : ℕ):ℝ) ≤
      (12*((k:ℝ)+1)*(8/9:ℝ)^(L-1))*(T:ℝ) := by
  let P := (range (T+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p^L ≤ T)
  let W (p : ℕ) : ℕ := (T/p^Nat.log p T+1)*((k+1)*((p+1)/2)^(Nat.log p T-1))
  let C : ℝ := 6*(T:ℝ)*((k:ℝ)+1)*(8/9:ℝ)^(L-1)
  change ((∑ p ∈ P, W p : ℕ):ℝ) ≤ _
  have hlogT : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast hT)
  have hsubset (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ T := by
    obtain ⟨hb,hp',_,_⟩ := mem_filter.mp hp
    exact ⟨hp', by have := mem_range.mp hb; omega⟩
  have hpoint (p : ℕ) (hp : p ∈ P) : (W p:ℝ)*Real.log (T:ℝ) ≤ C*(Real.log (p:ℝ)/(p:ℝ)) := by
    obtain ⟨_,_,hp',hpp⟩ := mem_filter.mp hp
    exact digitWeight k hT hp' hL hpp
  apply le_of_mul_le_mul_right _ hlogT
  calc
    ((∑ p ∈ P, W p : ℕ):ℝ)*Real.log (T:ℝ) =
        ∑ p ∈ P, (W p:ℝ)*Real.log (T:ℝ) := by rw [Nat.cast_sum, sum_mul]
    _ ≤ ∑ p ∈ P, C*(Real.log (p:ℝ)/(p:ℝ)) := sum_le_sum hpoint
    _ = C*(∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ)) := (mul_sum ..).symm
    _ ≤ C*(2*Real.log (T:ℝ)) := mul_le_mul_of_nonneg_left
        (sumLogOverPrime P (by omega) hsubset) (by dsimp [C]; positivity)
    _ = (12*((k:ℝ)+1)*(8/9:ℝ)^(L-1))*(T:ℝ)*Real.log (T:ℝ) := by
      dsimp [C]
      ring

theorem uniformTail : ∀ k D : ℕ, 1 ≤ D → ∃ L ≥ 2, ∃ T₁ : ℕ, ∀ T ≥ T₁,
    D * (∑ p ∈ (range (T + 1)).filter
        (fun p => p.Prime ∧ 2 < p ∧ p ^ L ≤ T),
      (T / p ^ Nat.log p T + 1) *
        ((k + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1))) ≤ T := by
  intro k D _
  obtain ⟨L,hL,hbudget⟩ := chooseDepth k D
  refine ⟨L,hL,2,?_⟩
  intro T hT
  let S : ℕ := ∑ p ∈ (range (T + 1)).filter
        (fun p => p.Prime ∧ 2 < p ∧ p ^ L ≤ T),
      (T / p ^ Nat.log p T + 1) * ((k + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1))
  change D*S ≤ T
  have hh : (D:ℝ)*(S:ℝ) ≤ (T:ℝ) := by
    calc
      _ ≤ (D:ℝ)*((12*((k:ℝ)+1)*(8/9:ℝ)^(L-1))*(T:ℝ)) :=
        mul_le_mul_of_nonneg_left (tailBound k (by omega) hL) (by positivity)
      _ = ((D:ℝ)*(12*((k:ℝ)+1)*(8/9:ℝ)^(L-1)))*(T:ℝ) := by ring
      _ ≤ 1*(T:ℝ) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := one_mul _
  exact_mod_cast hh

end Erdos396SmallPrimes

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 :=
  Erdos396SmallPrimes.uniformTail
