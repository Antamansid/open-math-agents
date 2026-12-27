import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1_H1_R2
import Mathlib

/-! A sharper local error bound for Chebyshev psi at a perfect power.
If k,m share d>1 then both endpoints b^m and p^k are d-th powers.
No such p^k can occur strictly after b^m within square-root distance. -/

open Real Finset Chebyshev

namespace PerfectPowerError

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383019
-- Credit: @Antamansid (adapted fixed-power argument)
lemma power_spacing {x h a b k : ℕ} (hh : h^2 ≤ x) (hk : 2 ≤ k)
    (hab : a < b) (ha : x ≤ a^k) (hx : 2 ≤ x) : x+h < b^k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have ap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at ha
    omega
  have hp : h ≤ a^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hh.trans (ha.trans (Nat.pow_le_pow_right ap (by omega)))
  calc
    x+h ≤ a^(j+1) + a^j := Nat.add_le_add ha hp
    _ = a^j * (a+1) := by rw [pow_succ, mul_add, mul_one]
    _ < b^j * b := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hab (by omega : j ≠ 0)) (by omega))
      (Nat.mul_le_mul_left _ hab)
    _ = b^(j+1) := (pow_succ _ _).symm

lemma root_mem {p k x : ℕ} (hk : 0 < k) :
    p ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / k)⌋₊ ↔ p^k ≤ x := by
  rw [one_div, Nat.le_floor_iff (by positivity),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  norm_cast

lemma common_power {x h m k p : ℕ} (hx : 2 ≤ x) (hh : h^2 ≤ x)
    (hm : ∃ b : ℕ, x = b^m) (hk : 2 ≤ k) (hl : x < p^k) (hu : p^k ≤ x+h) :
    Nat.Coprime k m := by
  by_contra hn
  change Nat.gcd k m ≠ 1 at hn
  have pos := Nat.gcd_pos_of_pos_left m (by omega : 0 < k)
  have hd : 2 ≤ Nat.gcd k m := by omega
  obtain ⟨b,hb⟩ := hm
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left k m
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right k m
  have ex : (b^j)^(Nat.gcd k m) = x := by rw [← pow_mul, Nat.mul_comm, ← hj, ← hb]
  have ep : (p^i)^(Nat.gcd k m) = p^k := by rw [← pow_mul, Nat.mul_comm, ← hi]
  have lt : b^j < p^i := lt_of_not_ge fun ge =>
    hl.not_ge (ep ▸ ex ▸ Nat.pow_le_pow_left ge (Nat.gcd k m))
  exact hu.not_gt ((power_spacing hh hd lt ex.ge hx).trans_eq ep)

lemma root_error {x h k m : ℕ} (hm : ∃ b : ℕ, x = b^m) (hx : 2 ≤ x) (hh : h^2 ≤ x) (hk : 2 ≤ k) :
    theta ((↑(x+h) : ℝ) ^ ((1 : ℝ) / k)) -
      theta ((x : ℝ) ^ ((1 : ℝ) / k)) ≤
      if Nat.Coprime k m then log (↑(x+h) : ℝ) / k else 0 := by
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
    exact le_antisymm (le_of_not_gt fun hba => au.not_gt (power_spacing hh hk hba bl.le hx))
      (le_of_not_gt fun hab => bu.not_gt (power_spacing hh hk hab al.le hx))
  have kn : 0 < (k : ℝ) := by positivity
  have hn : 0 ≤ log (↑(x+h) : ℝ) / k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x+h by omega))) kn.le
  change (∑ p ∈ S (x+h), log p) - (∑ p ∈ S x, log p) ≤ _
  rw [← sum_sdiff sub, add_sub_cancel_right]
  split
  case isFalse hkm =>
    have empty : S (x+h) \ S x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,hl,hu⟩ := rangeP hp
      exact hkm (common_power hx hh hm hk hl hu)
    rw [empty, sum_empty]
  refine (sum_le_card_nsmul _ _ (log (↑(x+h) : ℝ) / k) ?_).trans ?_
  · intro p hp
    obtain ⟨pp,_,pu⟩ := rangeP hp
    rw [le_div_iff₀ kn,mul_comm,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast pu)
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hn (by exact_mod_cast card)

end PerfectPowerError

theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R2.H1 := by
  intro x h m hx hh hm
  let N := ⌊log (↑(x+h) : ℝ) / log 2⌋₊
  have xr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have yr : (x : ℝ) ≤ (↑(x+h) : ℝ) := by exact_mod_cast Nat.le_add_right x h
  have nx : ⌊log (x : ℝ) / log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) yr) (Real.log_nonneg (by norm_num)))
  rw [psi_eq_theta_add_sum_theta' (xr.trans yr) (le_refl N),
      psi_eq_theta_add_sum_theta' xr nx, add_sub_add_comm, ← sum_sub_distrib, sum_filter]
  exact add_le_add_right (sum_le_sum fun k hk =>
    PerfectPowerError.root_error hm hx hh (mem_Icc.mp hk).1) _
