import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2

import Mathlib

/-! Prime-pair correlations and the discrete Fourier energy of shifted weights. -/
namespace ShiftSpectrum
open Finset
open scoped Classical ComplexConjugate
theorem orth {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (a b : ℕ) (ha : a < m) (hb : b < m) :
    (∑ r ∈ range m, z^(a*r) * conj (z^(b*r))) =
      if a=b then (m:ℂ) else 0 := by
  let w := z^a * conj (z^b)
  have changeSum : (∑ r ∈ range m, z^(a*r) * conj (z^(b*r))) =
      ∑ r ∈ range m, w^r := by
    simp only [w,mul_pow,← map_pow,pow_mul]
  rw [changeSum]
  have unit : z^b * conj (z^b) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz.norm'_eq_one hm.ne']
    simp
  split
  next h =>
    have : w = 1 := by unfold w; rwa [h]
    simp [this]
  next h =>
    have ne : w ≠ 1 := by
      intro one
      apply h
      apply hz.pow_inj ha hb
      calc
        z^a = z^a * (z^b * conj (z^b)) := by rw [unit,mul_one]
        _ = w * z^b := by unfold w;ring
        _ = z^b := by rw [one,one_mul]
    have root : w^m = 1 := by
      rw [show w = z^a * conj (z^b) from rfl, mul_pow,← map_pow,
        ← pow_mul,← pow_mul,mul_comm a m,mul_comm b m,pow_mul,pow_mul,hz.pow_eq_one]
      simp
    have H := geom_sum_mul w m
    rw [root,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr ne)

theorem parseval {ι : Type} (A : Finset ι) (f : ι → ℕ) (w : ι → ℝ)
    (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : IsPrimitiveRoot z m)
    (lt : ∀ i ∈ A, f i < m) :
    (∑ r ∈ range m, ‖∑ i ∈ A, (w i:ℂ) * z^(f i*r)‖^2) =
      (m:ℝ) * ∑ i ∈ A, ∑ j ∈ A, if f i = f j then w i*w j else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
    map_mul,Complex.conj_ofReal,sum_mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  calc
    _ = (w i:ℂ) * w j * ∑ r ∈ range m, z^(f i*r)*conj (z^(f j*r)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [orth hm hz _ _ (lt _ hi) (lt _ hj)]
      split <;> simp
      ring

theorem transform : ∀ (v : ℕ → ℝ) (Q : Finset (Multiset ℕ)) (s : Multiset ℕ → ℕ)
    (M m : ℕ) (z : ℂ), 0 < m → IsPrimitiveRoot z m → (∀ t ∈ Q, M+s t ≤ m) →
    (∑ r ∈ range m, ‖(∑ t ∈ Q, z^(s t*r)) *
      (∑ a ∈ range M, (v a:ℂ)*z^(a*r))‖^2) =
    (m:ℝ) * ∑ t ∈ Q, ∑ u ∈ Q, ∑ a ∈ range M, ∑ b ∈ range M,
      if a+s t = b+s u then v a*v b else 0 := by
  intro v Q s M m z hm hz lt
  let A := Q ×ˢ range M
  let f := fun t : Multiset ℕ × ℕ => t.2+s t.1
  let w := fun t : Multiset ℕ × ℕ => v t.2
  have B : ∀ i ∈ A, f i < m := by
    rintro ⟨t,a⟩ h
    obtain ⟨ht,ha⟩ := mem_product.mp h
    exact (Nat.add_lt_add_right (mem_range.mp ha) _).trans_le (lt t ht)
  have E := parseval A f w m hm z hz B
  unfold A f w at E
  simp only [sum_product] at E
  refine Eq.trans ?_ (E.trans ?_)
  · apply sum_congr rfl
    intro r _
    congr 2
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro a _
    rw [add_mul,pow_add]
    ring
  congr 1
  apply sum_congr rfl
  intro t _
  rw [sum_comm]

end ShiftSpectrum

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2.H2 := ShiftSpectrum.transform
