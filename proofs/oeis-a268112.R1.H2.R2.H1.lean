import OMAReductions.R_oeis_a268112_R1_H2_R2
import Mathlib

/-! Removing two equal extreme digits in harmonic numerator divisibility. -/

namespace HarmonicEndpoint

open Finset

def good (p : ℕ) (x : ℚ) : Prop :=
  ∃ (d : ℕ) (a : ℤ), ¬ p ∣ d ∧ x*d = a

variable {p : ℕ} {x y : ℚ}

theorem gn (hp : p.Prime) (n : ℕ) : good p n :=
  ⟨1,n,hp.not_dvd_one,by simp⟩

theorem gz (hp : p.Prime) : good p 0 := by simpa using gn hp 0

theorem gm (hp : p.Prime) (h : good p x) (k : good p y) : good p (x*y) := by
  obtain ⟨d,a,hd,ha⟩ := h
  obtain ⟨e,b,he,hb⟩ := k
  refine ⟨d*e,a*b,fun h => (hp.dvd_mul.mp h).elim hd he,?_⟩
  push_cast
  rw [← ha,← hb]
  ring

theorem ga (hp : p.Prime) (h : good p x) (k : good p y) : good p (x+y) := by
  obtain ⟨d,a,hd,ha⟩ := h
  obtain ⟨e,b,he,hb⟩ := k
  refine ⟨d*e,a*e+b*d,fun h => (hp.dvd_mul.mp h).elim hd he,?_⟩
  push_cast
  rw [← ha,← hb]
  ring

theorem gs (hp : p.Prime) (h : good p x) (k : good p y) : good p (x-y) := by
  obtain ⟨d,a,hd,ha⟩ := k
  rw [sub_eq_add_neg]
  exact ga hp h ⟨d,-a,hd,by rw [neg_mul,ha,Int.cast_neg]⟩

theorem gsum (hp : p.Prime) (n : ℕ) (f : ℕ → ℚ)
    (h : ∀ i < n, good p (f i)) : good p (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simpa using gz hp
  | succ n ih =>
    rw [sum_range_succ]
    exact ga hp (ih fun i hi => h i (by omega)) (h n (by omega))

theorem gu {n : ℕ} (h : ¬ p ∣ n) : good p (1 / (n:ℚ)) := by
  have hn : n ≠ 0 := fun e => h (e.symm ▸ dvd_zero _)
  exact ⟨n,1,h,by rw [div_mul_cancel₀ _ (by positivity),Int.cast_one]⟩

theorem divPower (hp : p.Prime) (r : ℚ) (e : ℕ) (he : e ≠ 0) :
    (p:ℤ)^e ∣ r.num ↔ good p (r / (p:ℚ)^e) := by
  have pp := hp.pos
  have dr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have eq : r * (r.den : ℚ) = r.num := (div_eq_iff dr).mp (Rat.num_div_den r) |>.symm
  constructor
  · intro h
    have h' : p ∣ r.num.natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self _ he).trans h)
    have hden : ¬ p ∣ r.den := fun e => hp.not_dvd_one
      (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd h' e)
    obtain ⟨a,ha⟩ := h
    refine ⟨r.den,a,hden,?_⟩
    rw [div_mul_eq_mul_div,eq,ha]
    push_cast
    field_simp
  · rintro ⟨d,a,hd,ha⟩
    have he : r.num * (d:ℤ) = (p:ℤ)^e * (a*r.den) := by
      have hh : (r.num:ℚ)*d = (p:ℚ)^e*((a:ℚ)*r.den) := by
        rw [← eq,← ha]
        field_simp
      exact_mod_cast hh
    have hw : (p:ℤ)^e ∣ r.num * (d:ℤ) := ⟨_,he⟩
    rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hw
    rw [← Nat.cast_pow,Int.natCast_dvd]
    exact ((hp.coprime_iff_not_dvd.mpr hd).pow_left e).dvd_of_dvd_mul_right hw

def u (p i : ℕ) : ℚ := if p ∣ i then 0 else 1 / i

theorem ug (hp : p.Prime) (i : ℕ) : good p (u p i) := by
  unfold u
  split_ifs with h
  · exact gz hp
  · exact gu h

theorem unit_correction (hp : p.Prime) {N : ℕ} (hn : p ∣ N) (i : ℕ) (hi : i < N) :
    good p ((u p i * u p (N-i) + (u p (i%p))^2) / p) := by
  by_cases h : p ∣ i
  · simpa [u,h,(Nat.dvd_mod_iff (dvd_refl p)).mpr h] using gz hp
  have hr : ¬ p ∣ i % p := mt (Nat.dvd_mod_iff (dvd_refl p)).mp h
  have hj : ¬ p ∣ N-i := mt (Nat.dvd_sub_iff_right hi.le hn).mp h
  have he : p ∣ (i%p)^2 + i*(N-i) := by
    have e : i%p ≡ i [MOD p] := Nat.mod_mod _ _
    have eq : i^2 + i*(N-i) = i*N := by rw [sq,← mul_add,Nat.add_sub_of_le hi.le]
    exact Nat.modEq_zero_iff_dvd.mp (((e.pow 2).add_right (i*(N-i))).trans
      (Nat.modEq_zero_iff_dvd.mpr (eq.symm ▸ dvd_mul_of_dvd_right hn i)))
  obtain ⟨a,ha⟩ := he
  have hq : (i%p:ℕ)^2 + i*(N-i) = p*a := ha
  have hv : ((↑(i%p):ℚ))^2 + (i:ℚ)*(↑(N-i):ℚ) = (p:ℚ)*a := by exact_mod_cast hq
  have hp0 := hp.pos
  have hi0 : i ≠ 0 := by intro e; exact h (e.symm ▸ dvd_zero _)
  have hj0 : N-i ≠ 0 := by omega
  have hr0 : i%p ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
  have eq : (u p i * u p (N-i) + (u p (i%p))^2) / p =
      a * (u p i * u p (N-i) * (u p (i%p) * u p (i%p))) := by
    simp only [u,if_neg h,if_neg hr,if_neg hj]
    field_simp
    linear_combination hv
  rw [eq]
  exact gm hp (gn hp a) (gm hp (gm hp (ug hp _) (ug hp _)) (gm hp (ug hp _) (ug hp _)))

theorem repeated (p t : ℕ) :
    ∑ i ∈ range (t*p), (u p (i%p))^2 = (t:ℚ) * ∑ i ∈ range p, (u p i)^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem pair (p N : ℕ) (hn : p ∣ N) (i : ℕ) (hi : i < N) :
    u p i + u p (N-i) = N * (u p i * u p (N-i)) := by
  by_cases h : p ∣ i
  · simp [u,h,(Nat.dvd_sub_iff_right hi.le hn).mpr h]
  have h' := mt (Nat.dvd_sub_iff_right hi.le hn).mp h
  have hi0 : i ≠ 0 := by intro e; exact h (e.symm ▸ dvd_zero _)
  have hj0 : N-i ≠ 0 := by omega
  simp only [u,if_neg h,if_neg h']
  field_simp
  rw [Nat.cast_sub hi.le]
  ring

theorem block (hp : p.Prime) (hp3 : 3 ≤ p) {N : ℕ} (hn : p^2 ∣ N) :
    good p ((∑ i ∈ range N, u p i) / (p:ℚ)^3) := by
  obtain ⟨t,ht⟩ := hn
  have hn' : p ∣ N := ⟨p*t, by rw [ht]; ring⟩
  let f (i : ℕ) := u p i * u p (N-i)
  have he : ∑ i ∈ range N, u p (N-i) = ∑ i ∈ range N, u p i := by
    have e : ∑ i ∈ range N, u p (i+1) = ∑ i ∈ range N, u p i := by
      have hh := sum_range_succ' (u p) N
      rw [sum_range_succ, show u p 0 = 0 by simp [u],show u p N = 0 by simp [u,hn']] at hh
      simpa using hh.symm
    rw [← e, ← sum_range_reflect (fun j => u p (j+1)) N]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show N-1-i+1 = N-i by omega]
  have hsum : 2 * ∑ i ∈ range N, u p i = N * ∑ i ∈ range N, f i := by
    rw [two_mul]
    conv_lhs => rhs; rw [← he]
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i hi => pair p N hn' i (mem_range.mp hi)
  have hp0 := hp.pos
  have ga' : good p ((∑ i ∈ range N, f i) / p) := by
    have g := gsum hp N (fun i => (f i+(u p (i%p))^2) / p) (unit_correction hp hn')
    rw [← sum_div,sum_add_distrib] at g
    have ge : (∑ i ∈ range N, (u p (i%p))^2) =
        ((t*p:ℕ):ℚ) * ∑ i ∈ range p, (u p i)^2 := by
      rw [show N = t*p*p by rw [ht];ring,repeated]
    rw [ge, Nat.cast_mul, add_div, show (t:ℚ)*p*(∑ i ∈ range p, (u p i)^2)/p =
        (t:ℚ)*(∑ i ∈ range p, (u p i)^2) by field_simp] at g
    have gg := gm hp (gn hp t) (gsum hp p (fun i => (u p i)^2)
      (fun i _ => by rw [sq]; exact gm hp (ug hp _) (ug hp _)))
    simpa using gs hp g gg
  have h2 : good p (1/2) := by
    have hnd : ¬ p ∣ 2 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    simpa using gu hnd
  have ht' : (N:ℚ) = (p:ℚ)^2*t := by exact_mod_cast ht
  rw [ht'] at hsum
  convert gm hp h2 (gm hp (gn hp t) ga') using 1
  field_simp
  linear_combination hsum

open OMA.S_oeis_a268112

theorem split_H (hp : p.Prime) (k : ℕ) :
    H k = H (k/p) / p + ∑ i ∈ range (k+1), u p i := by
  have step (n : ℕ) : H (n+1) = H n + (1:ℚ)/(n+1:ℕ) := by
    unfold H
    exact sum_Icc_succ_top (by omega) _
  induction k with
  | zero => simp [H,u]
  | succ k ih =>
    rw [step,ih,sum_range_succ _ (k+1)]
    by_cases h : p ∣ k+1
    · have hq : k+1 = (k/p+1)*p := by
        rw [← Nat.succ_div_of_dvd h,Nat.div_mul_cancel h]
      have hp0 := hp.pos
      rw [Nat.succ_div_of_dvd h,step,show u p (k+1) = 0 by simp [u,h]]
      have hh : (1:ℚ)/(k+1:ℕ) = (1:ℚ)/(k/p+1:ℕ)/p := by
        rw [div_div,← Nat.cast_mul,← hq]
      rw [hh]
      ring
    · rw [Nat.succ_div_of_not_dvd h,show u p (k+1) = (1:ℚ)/(k+1:ℕ) by simp [u,h]]
      ring

theorem descent (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : p^2 ∣ k ∨ p^2 ∣ k+1) :
    (p:ℤ)^3 ∣ (H k).num ↔ (p:ℤ)^4 ∣ (H (k/p)).num := by
  have hu : good p ((∑ i ∈ range (k+1), u p i) / (p:ℚ)^3) := by
    rcases hc with h|h
    · have hd : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
      rw [sum_range_succ, show u p k = 0 by simp [u,hd],add_zero]
      exact block hp hp3 h
    · exact block hp hp3 h
  rw [divPower hp _ 3 (by decide),divPower hp _ 4 (by decide)]
  rw [split_H hp k,add_div,div_div,← pow_succ']
  exact ⟨fun h => by simpa using gs hp h hu,fun h => ga hp h hu⟩

end HarmonicEndpoint

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R2.H1 := HarmonicEndpoint.descent
