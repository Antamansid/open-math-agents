import OMAReductions.R_oeis_a141116_R1
import Mathlib

/-! A Fourier criterion for primes with unequal adjacent decimal digits.

The major arcs are the frequencies k/N within n²/(dN) of a rational
of denominator d ≤ n², where N = 10^n. They include zero.
Both bounds are for signed real sums. Fourier inversion converts their
sum into a von Mangoldt count. The higher prime powers are removed
unconditionally using the Chebyshev bound and the exact language size. -/

namespace OMA.R_oeis_a141116_R1_H2_R1

open Finset ArithmeticFunction
open scoped ZMod

private theorem clean_card (n : ℕ) (hn : 1 ≤ n) :
    ((Ico 1 (10 ^ n)).filter (fun x : ℕ => (Nat.digits 10 x).length = n ∧
        List.IsChain (· ≠ ·) (Nat.digits 10 x))).card = 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    let S := (Ico 1 (10 ^ n)).filter (fun x : ℕ => (Nat.digits 10 x).length = n ∧
      List.IsChain (· ≠ ·) (Nat.digits 10 x))
    let digit := fun x : ℕ => (range 10).erase (x % 10)
    have hcard : (S.sigma digit).card = 9 ^ (n + 1) := by
      have hd x : (digit x).card = 9 := by
        dsimp only [digit]
        rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt x (by decide : 0 < 10))), card_range]
      change S.card = _ at ih
      rw [card_sigma, show (∑ x ∈ S, (digit x).card) = ∑ _x ∈ S, (9 : ℕ) from
        sum_congr rfl fun x _ => hd x, sum_const, smul_eq_mul, ih, pow_succ]
    rw [← hcard]
    symm
    apply card_bij (fun z _ => z.2 + 10 * z.1)
    · rintro ⟨x, d⟩ hz
      obtain ⟨hx, hd⟩ := mem_sigma.mp hz
      obtain ⟨hxi, hxl, hxc⟩ := mem_filter.mp hx
      obtain ⟨hx1, hxU⟩ := mem_Ico.mp hxi
      obtain ⟨hne, hd10⟩ := mem_erase.mp hd
      have hdlt := mem_range.mp hd10
      dsimp only at hx1 hxU hdlt hne hxl hxc
      refine mem_filter.mpr ⟨mem_Ico.mpr ?_, ?_⟩
      · rw [pow_succ]
        dsimp
        omega
      · dsimp
        rw [Nat.digits_add 10 (by decide) d x hdlt (Or.inr (by omega)), List.length_cons, hxl]
        refine ⟨rfl, hxc.cons ?_⟩
        intro a ha
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x ≠ 0)] at ha
        simp at ha
        exact ha ▸ hne
    · rintro ⟨x, d⟩ hz ⟨y, e⟩ hw heq
      have hd := mem_range.mp (mem_erase.mp (mem_sigma.mp hz).2).2
      have he := mem_range.mp (mem_erase.mp (mem_sigma.mp hw).2).2
      dsimp at hd he heq
      have hxy : x = y := by omega
      have hde : d = e := by omega
      subst y e
      rfl
    · intro z hz
      obtain ⟨hzi, hzl, hzc⟩ := mem_filter.mp hz
      obtain ⟨hz1, hzU⟩ := mem_Ico.mp hzi
      rw [pow_succ] at hzU
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : z ≠ 0)] at hzl hzc
      rw [List.length_cons] at hzl
      have hx : z / 10 ≠ 0 := by
        intro he
        rw [he, Nat.digits_zero, List.length_nil] at hzl
        omega
      refine ⟨⟨z / 10, z % 10⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ?_,
        Nat.succ.inj hzl, hzc.tail⟩, mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩⟩, ?_⟩
      · dsimp
        omega
      · apply hzc.rel_head?
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
        simp
      · exact Nat.mod_lt _ (by decide)
      · exact Nat.mod_add_div z 10

private theorem fourier_pair {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (A : Finset ℕ) :
    ∑ k : ZMod N, ((∑ x ∈ A, ZMod.stdAddChar ((x : ZMod N) * k)) * ZMod.dft f k).re =
    (N : ℝ) * ∑ x ∈ A, (f (x : ZMod N)).re := by
  have inv (x : ZMod N) :
      ∑ k : ZMod N, ZMod.stdAddChar (x * k) * ZMod.dft f k = (N : ℂ) * f x := by
    have e := congrFun (ZMod.dft_dft f) (-x)
    rw [ZMod.dft_apply, neg_neg, smul_eq_mul] at e
    simpa only [mul_neg, neg_neg, mul_comm _ x, smul_eq_mul] using e
  simp only [sum_mul, Complex.re_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Complex.re_sum, inv]
  simp

private theorem exponential_gap (n : ℕ) (hn : 100 < n) :
    72 * (n : ℝ) * 4 ^ n < (9 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ, pow_succ]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (4 : ℝ) ^ n by positivity),
      show 0 < (9 : ℝ) ^ n by positivity]

private theorem higher_power_bound (n : ℕ) (hn : 100 < n) :
    Chebyshev.psi ((10 : ℝ) ^ n) - Chebyshev.theta ((10 : ℝ) ^ n) < (9 : ℝ) ^ n / 4 := by
  have h1 : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
  have hs : Real.sqrt ((10 : ℝ) ^ n) ≤ 4 ^ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hl : Real.log ((10 : ℝ) ^ n) ≤ n * 9 := by
    rw [Real.log_pow]
    have ht : Real.log 10 ≤ 9 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply (Chebyshev.psi_sub_theta_le h1).trans_lt
  calc
    _ ≤ 2 * (4 : ℝ) ^ n * (n * 9) :=
      mul_le_mul (by gcongr) hl (Real.log_nonneg h1) (by positivity)
    _ < _ := by linarith only [exponential_gap n hn]

private theorem weighted_implies_prime (n : ℕ) (hn : 100 < n) (A : Finset ℕ)
    (hA : A ⊆ Ioc 0 (10 ^ n))
    (hweight : (9 : ℝ) ^ n / 4 ≤ ∑ x ∈ A, vonMangoldt x) :
    ∃ x ∈ A, Nat.Prime x := by
  by_contra! h
  have hsub : A ⊆ (Ioc 0 (10 ^ n)).filter (fun x : ℕ => ¬ x.Prime) := by
    intro x hx
    exact mem_filter.mpr ⟨hA hx, h x hx⟩
  have hb := higher_power_bound n hn
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, show ⌊(10 : ℝ) ^ n⌋₊ = (10 : ℕ) ^ n by
    simpa using Nat.floor_natCast (R := ℝ) (10 ^ n)] at hb
  exact hb.not_ge (hweight.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => vonMangoldt_nonneg)))

/-- Major arcs supply at least half the uniform prediction. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    let A := (Ico 1 (10 ^ n)).filter (fun x : ℕ => (Nat.digits 10 x).length = n ∧
      List.IsChain (· ≠ ·) (Nat.digits 10 x))
    let f : ZMod (10 ^ n) → ℂ := fun j => vonMangoldt j.val
    let M := univ.filter (fun k : ZMod (10 ^ n) => ∃ d ∈ Icc 1 (n ^ 2),
      ((d : ZMod (10 ^ n)) * k).val ≤ n ^ 2 ∨ (-((d : ZMod (10 ^ n)) * k)).val ≤ n ^ 2)
    let T := fun k : ZMod (10 ^ n) =>
      ((∑ x ∈ A, ZMod.stdAddChar ((x : ZMod (10 ^ n)) * k)) * ZMod.dft f k).re
    (10 : ℝ) ^ n * A.card / 2 ≤ ∑ k ∈ M, T k

/-- Minor arcs lose at most a quarter of the uniform prediction. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    let A := (Ico 1 (10 ^ n)).filter (fun x : ℕ => (Nat.digits 10 x).length = n ∧
      List.IsChain (· ≠ ·) (Nat.digits 10 x))
    let f : ZMod (10 ^ n) → ℂ := fun j => vonMangoldt j.val
    let M := univ.filter (fun k : ZMod (10 ^ n) => ∃ d ∈ Icc 1 (n ^ 2),
      ((d : ZMod (10 ^ n)) * k).val ≤ n ^ 2 ∨ (-((d : ZMod (10 ^ n)) * k)).val ≤ n ^ 2)
    let T := fun k : ZMod (10 ^ n) =>
      ((∑ x ∈ A, ZMod.stdAddChar ((x : ZMod (10 ^ n)) * k)) * ZMod.dft f k).re
    (-((10 : ℝ) ^ n * A.card / 4) ≤ ∑ k ∈ Mᶜ, T k)

theorem main : H1 → H2 → OMA.R_oeis_a141116_R1.H2 := by
  intro h1 h2 n hn
  let A := (Ico 1 (10 ^ n)).filter (fun x : ℕ => (Nat.digits 10 x).length = n ∧
    List.IsChain (· ≠ ·) (Nat.digits 10 x))
  let f : ZMod (10 ^ n) → ℂ := fun j => vonMangoldt j.val
  let M := univ.filter (fun k : ZMod (10 ^ n) => ∃ d ∈ Icc 1 (n ^ 2),
    ((d : ZMod (10 ^ n)) * k).val ≤ n ^ 2 ∨ (-((d : ZMod (10 ^ n)) * k)).val ≤ n ^ 2)
  let T := fun k : ZMod (10 ^ n) =>
    ((∑ x ∈ A, ZMod.stdAddChar ((x : ZMod (10 ^ n)) * k)) * ZMod.dft f k).re
  have ha : (10 : ℝ) ^ n * A.card / 2 ≤ ∑ k ∈ M, T k := h1 n hn
  have hb : -((10 : ℝ) ^ n * A.card / 4) ≤ ∑ k ∈ Mᶜ, T k := h2 n hn
  have hc : (A.card : ℝ) = (9 : ℝ) ^ n := by
    exact_mod_cast clean_card n (by omega)
  have hw : ∑ x ∈ A, (f (x : ZMod (10 ^ n))).re = ∑ x ∈ A, vonMangoldt x := by
    refine sum_congr rfl fun x hx => ?_
    have hlt : x < 10 ^ n := (mem_Ico.mp (mem_filter.mp hx).1).2
    simp [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hpair := fourier_pair f A
  rw [hw, Nat.cast_pow, Nat.cast_ofNat] at hpair
  have htotal : ∑ k ∈ M, T k + ∑ k ∈ Mᶜ, T k =
      (10 : ℝ) ^ n * ∑ x ∈ A, vonMangoldt x := (sum_add_sum_compl M T).trans hpair
  have hmass : (9 : ℝ) ^ n / 4 ≤ ∑ x ∈ A, vonMangoldt x := by
    rw [hc] at ha hb
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 10 ^ n by positivity)
    linarith only [ha, hb, htotal]
  have hsub : A ⊆ Ioc 0 (10 ^ n) := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_Ioc.mpr ⟨hl, hu.le⟩
  obtain ⟨x, hx, hp⟩ := weighted_implies_prime n hn A hsub hmass
  exact ⟨x, hp, (mem_filter.mp hx).2⟩

end OMA.R_oeis_a141116_R1_H2_R1
