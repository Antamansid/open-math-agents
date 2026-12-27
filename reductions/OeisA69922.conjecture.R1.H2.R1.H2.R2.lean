import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1
import Mathlib

/-! A local prime-power error bound in intervals of length at most the square root.
The Chebyshev psi increment suffices if it beats a harmonic sum times the
logarithm of the right endpoint. The lower bound is an open analytic input. -/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R2

open Real Finset Chebyshev

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 17 → n % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 17 < n → n % 2 = 1 →
    let x := n^n
    let y := x + n^2
    (∑ k ∈ Icc 2 ⌊log y / log 2⌋₊, log y / k) < psi y - psi x

lemma power_spacing {x h a b k : ℕ} (hh : h^2 ≤ x) (hk : 2 ≤ k)
    (hab : a < b) (ha : x < a^k) : x+h < b^k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have ap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at ha
  have hp : h ≤ a^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hh.trans (ha.le.trans (Nat.pow_le_pow_right ap (by omega)))
  calc
    x+h < a^(j+1) + a^j := Nat.add_lt_add_of_lt_of_le ha hp
    _ = a^j * (a+1) := by rw [pow_succ, mul_add, mul_one]
    _ ≤ b^j * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = b^(j+1) := (pow_succ _ _).symm

lemma root_mem {p k x : ℕ} (hk : 0 < k) :
    p ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / k)⌋₊ ↔ p^k ≤ x := by
  rw [one_div, Nat.le_floor_iff (by positivity),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  norm_cast

lemma root_error {x h k : ℕ} (hx : 2 ≤ x) (hh : h^2 ≤ x) (hk : 2 ≤ k) :
    theta ((↑(x+h) : ℝ) ^ ((1 : ℝ) / k)) -
      theta ((x : ℝ) ^ ((1 : ℝ) / k)) ≤ log (↑(x+h) : ℝ) / k := by
  let S := fun y : ℕ => (Ioc 0 ⌊(y : ℝ) ^ ((1 : ℝ) / k)⌋₊).filter Nat.Prime
  have kp : 0 < k := by omega
  have mem (p y : ℕ) : p ∈ S y ↔ (0 < p ∧ p^k ≤ y) ∧ p.Prime := by
    simp only [S, mem_filter, mem_Ioc, root_mem kp]
  have sub : S x ⊆ S (x+h) := by
    intro p hp
    rw [mem] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.le_add_right _ _)⟩,hp.2⟩
  have rangeP {p : ℕ} (hp : p ∈ S (x+h) \ S x) :
      0 < p ∧ x < p^k ∧ p^k ≤ x+h := by
    rw [mem_sdiff,mem,mem] at hp
    exact ⟨hp.1.1.1,lt_of_not_ge (fun he => hp.2 ⟨⟨hp.1.1.1,he⟩,hp.1.2⟩),hp.1.1.2⟩
  have card : #(S (x+h) \ S x) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,al,au⟩ := rangeP ha
    obtain ⟨_,bl,bu⟩ := rangeP hb
    exact le_antisymm (le_of_not_gt fun hba => au.not_gt (power_spacing hh hk hba bl))
      (le_of_not_gt fun hab => bu.not_gt (power_spacing hh hk hab al))
  have kn : 0 < (k : ℝ) := by positivity
  have hn : 0 ≤ log (↑(x+h) : ℝ) / k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x+h by omega))) kn.le
  change (∑ p ∈ S (x+h), log p) - (∑ p ∈ S x, log p) ≤ _
  rw [← sum_sdiff sub, add_sub_cancel_right]
  refine (sum_le_card_nsmul _ _ (log (↑(x+h) : ℝ) / k) ?_).trans ?_
  · intro p hp
    obtain ⟨pp,_,pu⟩ := rangeP hp
    rw [le_div_iff₀ kn,mul_comm,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast pu)
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hn (by exact_mod_cast card)

/-- A criterion at any integer endpoint. It uses no information about the
factorization of the endpoint or about the distribution of prime powers. -/
lemma prime_of_psi {x h : ℕ} (hx : 2 ≤ x) (hh : h^2 ≤ x)
    (gain : (∑ k ∈ Icc 2 ⌊log (↑(x+h) : ℝ) / log 2⌋₊,
      log (↑(x+h) : ℝ) / k) < psi (↑(x+h) : ℝ) - psi x) :
    ∃ p : ℕ, x < p ∧ p ≤ x+h ∧ p.Prime := by
  let N := ⌊log (↑(x+h) : ℝ) / log 2⌋₊
  have xr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have yr : (x : ℝ) ≤ (↑(x+h) : ℝ) := by exact_mod_cast Nat.le_add_right x h
  have nx : ⌊log (x : ℝ) / log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) yr) (Real.log_nonneg (by norm_num)))
  by_contra miss
  have eq : theta (↑(x+h) : ℝ) = theta x := by
    unfold theta
    simp only [Nat.floor_natCast]
    congr 1
    ext p
    simp only [mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨hp,hu⟩,pr⟩ =>
      ⟨⟨hp,le_of_not_gt fun hl => miss ⟨p,hl,hu,pr⟩⟩,pr⟩,
      fun ⟨⟨hp,hu⟩,pr⟩ => ⟨⟨hp,hu.trans (Nat.le_add_right _ _)⟩,pr⟩⟩
  apply gain.not_ge
  rw [psi_eq_theta_add_sum_theta' (xr.trans yr) (le_refl N),
      psi_eq_theta_add_sum_theta' xr nx, eq, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_le_sum fun k hk => root_error hx hh (mem_Icc.mp hk).1

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1.H2 := by
  intro small large n hn odd
  by_cases hs : n ≤ 17
  · exact small n hn hs odd
  have hx : 2 ≤ n^n := (show 2 ≤ n by omega).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ n by omega))
  have hh : (n^2)^2 ≤ n^n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨p,hl,hu,pr⟩ := prime_of_psi hx hh (large n (by omega) odd)
  have po := pr.eq_two_or_odd.resolve_left (by omega)
  have no : n^n % 2 = 1 := by rw [Nat.pow_mod,odd,one_pow]; decide
  exact ⟨p-n^n,by omega,by omega,by omega,by rwa [Nat.add_sub_of_le hl.le]⟩

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R2
