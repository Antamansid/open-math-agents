import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1

import Mathlib
/-! Localizing Wilson-boundary pairs near q = 2p - 1. -/
namespace WilsonBand
open Nat Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f872f4be1b04492eb6fe612a18ac9bf8f02589c/reductions/oeis-a210642.R1.H1.R1.lean#L20-L41 (via LTS Wiki)
theorem factorial_reflection {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    ((p - 1 - j).factorial : ZMod p) * (j.factorial : ZMod p) =
      (-1 : ZMod p) ^ (j + 1) := by
  induction j with
  | zero => simpa only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.zero_add, pow_one] using @ZMod.wilsons_lemma p ⟨hp⟩
  | succ j ih =>
    have hprev := ih (by omega)
    have hsub : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    have hsum : (p - 1 - j) + (j + 1) = p := by omega
    have hneg : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    have hfac : ((p - 1 - j).factorial : ZMod p) =
        -((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hneg]
    rw [hfac] at hprev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = -(-((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p)
          * (j.factorial : ZMod p)) := by ring
      _ = _ := by rw [hprev, mul_neg_one]

def A : ℕ → ℕ
  | 0 => 1
  | i+1 => (2*i+1)^2 * A i

def D (h : ℕ) := ((A h : ℤ) + (-4)^h).natAbs

theorem transfer {q m : ℕ} (hm : q=2*m+1) (h : ℕ) :
    (4 : ZMod q)^h * ((m+h).factorial : ZMod q)^2 =
    (A h : ZMod q) * (m.factorial : ZMod q)^2 := by
  induction h with
  | zero => simp [A]
  | succ h ih =>
    have H : 2*(m:ZMod q) + 1 = 0 := by
      exact_mod_cast (show (((2*m+1:ℕ) : ZMod q)) = 0 by rw [← hm,ZMod.natCast_self])
    have e : 2*((m:ZMod q)+h+1) = 2*h+1 := by linear_combination H
    rw [pow_succ,← Nat.add_assoc, Nat.factorial_succ,A]
    push_cast
    calc
      _ = (2*((m:ZMod q)+h+1))^2 * (4^h*((m+h).factorial:ZMod q)^2) := by ring
      _ = _ := by rw [e,ih]; ring

theorem offset (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lo : 7 ≤ p) (lt : p < q)
    (fac : (p-1)! + 1 ≡ 0 [MOD q]) :
    let m := (q-1)/2
    let h := Nat.dist (p-1) m
    q ∣ D h := by
  have : Fact q.Prime := ⟨hq⟩
  let m := (q-1)/2
  let h := Nat.dist (p-1) m
  have hm : q = 2*m+1 := by
    have := hq.eq_two_or_odd
    unfold m
    omega
  have hw : ((p-1).factorial : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp fac)
  have he : Even (p-1) := by rw [Nat.even_iff]; have := hp.eq_two_or_odd; omega
  have hf := factorial_reflection hq (by omega : p-1 < q)
  rw [hw,pow_succ,he.neg_one_pow] at hf
  have he' : ((q-1-(p-1)).factorial : ZMod q) = 1 := by simpa using hf
  have hm' := factorial_reflection hq (by omega : m < q)
  rw [show q-1-m=m by omega,← sq,pow_succ (-1:ZMod q) m] at hm'
  have cases : (m+h=p-1 ∨ m+h=q-1-(p-1)) ∧ Even (m+h) := by
    simp only [h,Nat.dist,Nat.even_iff]
    have := Nat.even_iff.mp he
    omega
  have sign : (-1:ZMod q)^m = (-1)^h := by
    have H := cases.2.neg_one_pow (α:= ZMod q)
    rw [pow_add] at H
    calc
      _ = (-1:ZMod q)^m * ((-1)^h*(-1)^h) := by rw [← mul_pow]; simp
      _ = _ := by rw [← mul_assoc,H,one_mul]
  have H := transfer hm h
  have sq1 : ((m+h).factorial : ZMod q)^2 = 1 := by
    rcases cases.1 with h1|h1
    · rw [h1,hw]; norm_num
    · rw [h1,he']; simp
  rw [sq1,mul_one,hm',sign] at H
  change q ∣ ((A h : ℤ) + (-4)^h).natAbs
  rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs, dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [show (-4:ZMod q) = 4*(-1) by ring,mul_pow,H]
  rw [show (A h : ZMod q) * ((-1)^h * -1) * (-1)^h =
    -(A h : ZMod q) * ((-1)*(-1))^h by rw [mul_pow]; ring]
  simp
theorem Dpos (h : ℕ) : 0 < D h := by
  cases h with
  | zero => decide
  | succ h =>
    have odd (t : ℕ) : Odd (A t) := by
      induction t with
      | zero => simp [A]
      | succ t ih => rw [A]; exact (Odd.pow (show Odd (2*t+1) from ⟨_,rfl⟩)).mul ih
    unfold D
    apply Int.natAbs_pos.mpr
    intro he
    have H := (Int.odd_coe_nat _).mpr (odd (h+1))
    rw [eq_neg_of_add_eq_zero_left he] at H
    have ev := ((show Even (-4:ℤ) by decide).pow_of_ne_zero (Nat.succ_ne_zero h)).neg
    exact (Int.not_even_iff_odd.mpr H) ev

theorem upper (h : ℕ) : D h ≤ (2*h+2)^(2*h+1) := by
  have a (k : ℕ) (hk : k ≤ h) : A k ≤ (2*h+2)^(2*k) := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      rw [A,Nat.mul_succ,pow_add,mul_comm _ ((2*h+2)^2)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (ih (by omega))
  have b : 4^h ≤ (2*h+2)^(2*h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega : 2 ≤ 2*h+2) 2) _
  unfold D
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_pow,Int.natAbs_natCast,show (-4:ℤ).natAbs=4 by decide,pow_succ]
  exact (Nat.add_le_add (a h le_rfl) b).trans (by rw [← mul_two]; gcongr;omega)

def choices (h : ℕ) := (D h).primeFactors.filter fun q => 2*h+2 ≤ q

theorem choices_card (h : ℕ) : (choices h).card ≤ 2*h+1 := by
  apply (pow_le_pow_iff_right₀ (by omega : 1 < 2*h+2)).mp
  have dvd := Finset.prod_dvd_prod_of_subset (choices h) (D h).primeFactors id
    (filter_subset _ _)
  exact (Finset.pow_card_le_prod _ id _ (fun q hq => (mem_filter.mp hq).2)).trans
    ((Nat.le_of_dvd (Dpos h) (dvd.trans (Nat.prod_primeFactors_dvd _))).trans (upper h))
def pick (h q : ℕ) :=
  let m := (q-1)/2
  if q ∣ (m+h)!+1 then (m+h+1)*q else (m-h+1)*q

theorem pick_correct (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lo : 7 ≤ p) (lt : p < q)
    (fac : (p-1)! + 1 ≡ 0 [MOD q]) :
    p*q = pick (Nat.dist (p-1) ((q-1)/2)) q := by
  let m := (q-1)/2
  let h := Nat.dist (p-1) m
  have H := hq.eq_two_or_odd
  change p*q = if q ∣ (m+h)!+1 then (m+h+1)*q else (m-h+1)*q
  by_cases high : m+h=p-1
  · rw [if_pos (by rw [high]; exact Nat.modEq_zero_iff_dvd.mp fac)]
    exact congrArg (· * q) (by omega)
  have he : Even (p-1) := by rw [Nat.even_iff]; have := hp.eq_two_or_odd; omega
  have hw : ((p-1).factorial : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp fac)
  have hf := factorial_reflection hq (by omega : p-1 < q)
  have low : q-1-(p-1)=m+h ∧ p=m-h+1 := by simp only [h,Nat.dist,m] at *;omega
  rw [low.1,hw,pow_succ,he.neg_one_pow] at hf
  have he' : ((m+h).factorial : ZMod q) = 1 := by simpa using hf
  rw [if_neg]
  · exact congrArg (· * q) low.2
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,he',Nat.cast_one] at hz
  have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_num; simpa [one_add_one_eq_two] using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

def candidates (h : ℕ) := (choices h).image (pick h)

theorem count : ∀ K : ℕ, ({u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K} : Set ℕ).Finite ∧ ({u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K} : Set ℕ).ncard ≤ (K+1)^2 := by
  intro K
  let S := (range (K+1)).biUnion candidates
  have sub : ({u : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q] ∧ Nat.dist (p-1) ((q-1)/2) ≤ K} : Set ℕ) ⊆ S := by
    rintro u ⟨p,q,hp,hq,lo,lt,rfl,fac,le⟩
    let h := Nat.dist (p-1) ((q-1)/2)
    have H := hq.eq_two_or_odd
    have mem : q ∈ choices h := by
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hq,offset p q hp hq lo lt fac,(Dpos h).ne'⟩,by simp only [h,Nat.dist];omega⟩
    refine mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
    exact mem_image.mpr ⟨q,mem,(pick_correct p q hp hq lo lt fac).symm⟩
  refine ⟨S.finite_toSet.subset sub,?_⟩
  apply (Set.ncard_le_ncard sub S.finite_toSet).trans
  rw [Set.ncard_coe_finset]
  have sum (n : ℕ) : ∑ h ∈ range n, (2*h+1) = n^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];ring
  apply card_biUnion_le.trans
  rw [← sum]
  apply sum_le_sum
  intro h _
  exact card_image_le.trans (choices_card h)
end WilsonBand

theorem OMA.solution : OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H1_R1.H1 := WilsonBand.count
