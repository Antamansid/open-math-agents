import OMAReductions.R_mo_370280_R1_H2_R2
import Mathlib

/-! Digit lifting in the parameter of a Chebyshev congruence. -/

namespace ChebDigits
open Polynomial

open OMA.S_mo_370280

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/mo-370280.R1.lean#L295-L302 (via LTS Wiki)
private theorem zero_parameter (n : ℕ) : chebyshevValue 0 n = ⟨1, (n : ℤ)^2⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevValue]; rfl
  | one => simp [chebyshevValue]
  | more n first second =>
    simp only [chebyshevValue, Nat.cast_add, Nat.cast_one, Nat.cast_two] at first second ⊢
    rw [Chebyshev.T_add_two, map_sub, map_mul, map_mul, aeval_X, map_ofNat, second, first]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/mo-370280.R1.H2.R1.lean#L11-L27 (via LTS Wiki)
private theorem chebCoordinateDvd {c : ℤ} (n : ℕ) (x y : ℤ√c) :
    (n : ℤ√c) ∣ x-y ↔ x.re ≡ y.re [ZMOD n] ∧ x.im ≡ y.im [ZMOD n] := by
  constructor
  · rintro ⟨z,hz⟩
    have hr := congrArg Zsqrtd.re hz
    have hi := congrArg Zsqrtd.im hz
    simp at hr hi
    constructor
    · exact (Int.modEq_iff_dvd.mpr ⟨z.re, by simpa using hr⟩).symm
    · exact (Int.modEq_iff_dvd.mpr ⟨z.im, by simpa using hi⟩).symm
  · rintro ⟨hr,hi⟩
    obtain ⟨r,hr'⟩ := Int.modEq_iff_dvd.mp hr.symm
    obtain ⟨i,hi'⟩ := Int.modEq_iff_dvd.mp hi.symm
    refine ⟨⟨r,i⟩, ?_⟩
    ext
    · simpa using hr'
    · simpa using hi'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/mo-370280.R1.H2.R1.lean#L81-L92 (via LTS Wiki)
private theorem polynomial_contraction {R : Type*} [CommRing R] (f : R[X])
    (p x y : R) (s : ℕ) (hs : 0 < s) (hder : p ∣ f.derivative.eval y)
    (hxy : p^s ∣ x-y) : p^(s+1) ∣ f.eval x - f.eval y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hder
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
  rw [show y+(x-y) = x by ring, hv, hu] at hc
  refine ⟨c*p^j*u^2+v*u, ?_⟩
  rw [← hc]
  simp only [pow_succ]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/mo-370280.R1.H2.R1.lean#L94-L102 (via LTS Wiki)
private theorem chebyshev_contraction {R : Type*} [CommRing R] (n p s : ℕ)
    (hp : p ∣ n) (hs : 0 < s) (x y : R) (hxy : (p:R)^s ∣ x-y) :
    (p:R)^(s+1) ∣ (Chebyshev.T R n).eval x - (Chebyshev.T R n).eval y := by
  apply polynomial_contraction _ _ _ _ _ hs _ hxy
  obtain ⟨t, ht⟩ := hp
  rw [Chebyshev.T_derivative_eq_U, eval_mul]
  simp only [Int.cast_natCast, eval_natCast]
  rw [ht, Nat.cast_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

noncomputable def V (c t : ℤ) (n : ℕ) : ℤ√c :=
  (Chebyshev.T (ℤ√c) n).eval (⟨1,t⟩ : ℤ√c)

theorem one (c : ℤ) (n : ℕ) : V c 1 n = chebyshevValue c n := by
  rw [V,chebyshevValue,aeval_def,← eval_map, Chebyshev.map_T]

theorem recV (c t : ℤ) (i : ℕ) :
    (V c t (i+2)).re = 2*(V c t (i+1)).re + 2*c*t*(V c t (i+1)).im - (V c t i).re ∧
    (V c t (i+2)).im = 2*(V c t (i+1)).im + 2*t*(V c t (i+1)).re - (V c t i).im := by
  unfold V
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.T_add_two,eval_sub,eval_mul,
    eval_ofNat,eval_X]
  constructor <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring_nf
  simp

theorem scale (c d t m : ℤ) (h : c*t^2 ≡ d [ZMOD m]) (n : ℕ) :
    (V c t n).re ≡ (V d 1 n).re [ZMOD m] ∧
    (V c t n).im ≡ t*(V d 1 n).im [ZMOD m] := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more n h₀ h₁ =>
    rw [(recV c t n).1, (recV c t n).2, (recV d 1 n).1, (recV d 1 n).2]
    constructor
    · apply Int.ModEq.sub _ h₀.1
      apply Int.ModEq.add (h₁.1.mul_left 2)
      refine (h₁.2.mul_left (2*c*t)).trans ?_
      convert (h.mul_left 2).mul_right (V d 1 (n+1)).im using 1 <;> ring
    · rw [mul_sub,mul_add]
      apply Int.ModEq.sub _ h₀.2
      convert (h₁.2.mul_left 2).add (h₁.1.mul_left (2*t)) using 1
      ring

theorem contract {n p s : ℕ} (hpn : p ∣ n) (hs : 0 < s) {c d : ℤ}
    (hu : IsCoprime (2*c) (p:ℤ)) (hd : c ≡ d [ZMOD (p:ℤ)^s]) :
    (chebyshevValue c n).re ≡ (chebyshevValue d n).re [ZMOD (p:ℤ)^(s+1)] ∧
    c*(chebyshevValue c n).im^2 ≡ d*(chebyshevValue d n).im^2 [ZMOD (p:ℤ)^(s+1)] := by
  obtain ⟨u,v,huv⟩ := hu
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hd
  let t := 1 + u*((p:ℤ)^s*r)
  have ht : c*t^2 ≡ d [ZMOD (p:ℤ)^(s+1)] := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v*r - c*u^2*(p:ℤ)^j*r^2,?_⟩
    unfold t
    rw [show d = c+(p:ℤ)^j.succ*r by omega]
    simp only [pow_succ]
    linear_combination -((p:ℤ)^j*p*r)*huv
  have hx : (p:ℤ√c)^s ∣ (⟨1,t⟩:ℤ√c) - ⟨1,1⟩ := by
    rw [← Nat.cast_pow, chebCoordinateDvd]
    constructor
    · exact Int.ModEq.refl _
    · change t ≡ 1 [ZMOD ↑(p^s:ℕ)]
      rw [Nat.cast_pow]
      exact Int.modEq_iff_dvd.mpr ⟨-u*r,by unfold t;ring⟩
  have he := chebyshev_contraction n p s hpn hs _ _ hx
  rw [← Nat.cast_pow, chebCoordinateDvd, Nat.cast_pow] at he
  change (V c t n).re ≡ (V c 1 n).re [ZMOD (p:ℤ)^(s+1)] ∧
    (V c t n).im ≡ (V c 1 n).im [ZMOD (p:ℤ)^(s+1)] at he
  have e := scale c d t _ ht n
  rw [one] at he e
  refine ⟨he.1.symm.trans e.1,?_⟩
  refine (((he.2.symm.trans e.2).pow 2).mul_left c).trans ?_
  rw [mul_pow,← mul_assoc]
  exact ht.mul_right _

theorem unit_of_test {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (ho : Odd n) {c : ℤ}
    (hh : (chebyshevValue c n).im ≡ -1 [ZMOD n]) : IsCoprime (2*c) (p:ℤ) := by
  have hpi := Nat.prime_iff_prime_int.mp hp
  apply IsCoprime.mul_left
  · apply IsCoprime.symm
    rw [hpi.coprime_iff_not_dvd]
    intro h
    have h2 : p ∣ 2 := by exact_mod_cast h
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    rw [e] at hpn
    rw [Nat.odd_iff] at ho
    omega
  · apply IsCoprime.symm
    rw [hpi.coprime_iff_not_dvd]
    intro h
    have hv := (scale c 0 1 p (by simpa using Int.modEq_zero_iff_dvd.mpr h) n).2
    rw [one,one,zero_parameter,one_mul] at hv
    have hz : (chebyshevValue c n).im ≡ 0 [ZMOD p] := hv.trans
      (Int.modEq_zero_iff_dvd.mpr ((show (p:ℤ) ∣ n by exact_mod_cast hpn).trans
        (dvd_pow_self _ (by decide : 2 ≠ 0))))
    have hw : (-1:ℤ) ≡ 0 [ZMOD p] :=
      (hh.of_dvd (show (p:ℤ) ∣ n by exact_mod_cast hpn)).symm.trans hz
    exact hpi.not_dvd_one (by simpa using Int.modEq_zero_iff_dvd.mp hw)

noncomputable def F (n : ℕ) (d : ℤ) := d*(chebyshevValue d n).im^2

theorem digits {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (ho : Odd n) {c : ℤ}
    (hh : (chebyshevValue c n).im ≡ -1 [ZMOD n]) (d : ℤ) (hd : c ≡ d [ZMOD p])
    (s : ℕ) (hs : p^(s+1) ∣ n) :
    c ≡ (F n)^[s] d [ZMOD (p:ℤ)^(s+1)] := by
  induction s with
  | zero => simpa
  | succ s ih =>
    have hsm := (pow_dvd_pow p (Nat.le_succ (s+1))).trans hs
    have hu := unit_of_test hp hpn ho hh
    have he := (contract hpn (by omega : 0 < s+1) hu (ih hsm)).2
    have hw := hh.of_dvd (show (p:ℤ)^(s.succ+1) ∣ (n:ℤ) by exact_mod_cast hs)
    have hfix : c*(chebyshevValue c n).im^2 ≡ c [ZMOD (p:ℤ)^(s.succ+1)] := by
      simpa using (hw.pow 2).mul_left c
    rw [Function.iterate_succ_apply']
    exact hfix.symm.trans he

theorem uniqueness (n p : ℕ) (hp : p.Prime) (ho : Odd n) (s : ℕ) (hs : p^(s+1) ∣ n)
    (c d : ℤ) (hc : (chebyshevValue c n).im ≡ -1 [ZMOD n])
    (hd : (chebyshevValue d n).im ≡ -1 [ZMOD n]) (h : c ≡ d [ZMOD p]) :
    c ≡ d [ZMOD (p:ℤ)^(s+1)] := by
  have hpn := (dvd_pow_self p (Nat.succ_ne_zero s)).trans hs
  exact (digits hp hpn ho hc d h s hs).trans
    (digits hp hpn ho hd d (Int.ModEq.refl _) s hs).symm

theorem local_data (n : ℕ) (ho : Odd n) (c : ℤ)
    (h : (chebyshevValue c n).re ≡ 1 [ZMOD n] ∧ (chebyshevValue c n).im ≡ -1 [ZMOD n])
    (p s : ℕ) (hp : p.Prime) (hs : p^(s+1) ∣ n)
    (d : ℤ) (hd : c ≡ d [ZMOD p]) :
    c ≡ (F n)^[s] d [ZMOD (p:ℤ)^(s+1)] ∧
    (chebyshevValue d n).im ≡ -1 [ZMOD p] ∧
    (chebyshevValue ((F n)^[s-1] d) n).re ≡ 1 [ZMOD (p:ℤ)^(s+1)] := by
  have hpn := (dvd_pow_self p (Nat.succ_ne_zero s)).trans hs
  have hr := h.1.of_dvd (show (p:ℤ)^(s+1) ∣ (n:ℤ) by exact_mod_cast hs)
  have he := scale c d 1 p (by simpa using hd) n
  rw [one,one,one_mul] at he
  refine ⟨digits hp hpn ho h.2 d hd s hs,he.2.symm.trans (h.2.of_dvd (by exact_mod_cast hpn)),?_⟩
  cases s with
  | zero =>
    rw [pow_one] at hr ⊢
    exact he.1.symm.trans hr
  | succ s =>
    have prev := digits hp hpn ho h.2 d hd s ((pow_dvd_pow p (Nat.le_succ (s+1))).trans hs)
    exact (contract hpn (by omega : 0 < s+1) (unit_of_test hp hpn ho h.2) prev).1.symm.trans hr



def Stage (n p s : ℕ) (c : ℤ) : Prop :=
  let d := c % (p:ℤ)
  IsCoprime (2*c) (p:ℤ) ∧ c ≡ (F n)^[s] d [ZMOD (p:ℤ)^(s+1)] ∧
  (chebyshevValue d n).im ≡ -1 [ZMOD p] ∧
  (chebyshevValue ((F n)^[s-1] d) n).re ≡ 1 [ZMOD (p:ℤ)^(s+1)]

theorem recover (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (c : ℤ) (s : ℕ) (h : Stage n p s c) (hprev : Stage n p (s-1) c) :
    (chebyshevValue c n).re ≡ 1 [ZMOD (p:ℤ)^(s+1)] ∧
    (chebyshevValue c n).im ≡ -1 [ZMOD (p:ℤ)^(s+1)] := by
  let d := c % (p:ℤ)
  have hc : c ≡ d [ZMOD p] := by simp [d, Int.ModEq]
  have hw := scale c d 1 p (by simpa using hc) n
  rw [one,one,one_mul] at hw
  have hi := hw.2.trans h.2.2.1
  cases s with
  | zero =>
    rw [pow_one]
    exact ⟨hw.1.trans (by simpa using h.2.2.2),hi⟩
  | succ s =>
    have prev : c ≡ (F n)^[s] d [ZMOD (p:ℤ)^(s+1)] := hprev.2.1
    have hu := h.1
    obtain ⟨hr,hf⟩ := contract hpn (by omega : 0 < s+1) hu prev
    refine ⟨hr.trans h.2.2.2,?_⟩
    let u := (chebyshevValue c n).im
    have he : c ≡ c*u^2 [ZMOD (p:ℤ)^(s+2)] := by
      have hh : c ≡ (F n)^[s+1] d [ZMOD (p:ℤ)^(s+2)] := h.2.1
      rw [Function.iterate_succ_apply'] at hh
      exact hh.trans hf.symm
    have hpi := Nat.prime_iff_prime_int.mp hp
    have notDvd := hpi.coprime_iff_not_dvd.mp hu.symm
    have aux : IsCoprime (p:ℤ) (c*(u-1)) := by
      apply hpi.coprime_iff_not_dvd.mpr
      intro hd
      rcases hpi.dvd_or_dvd hd with hd|hd
      · exact notDvd (dvd_mul_of_dvd_right hd _)
      · have ht : (p:ℤ) ∣ (-1-u) := Int.modEq_iff_dvd.mp hi
        have h2 : (p:ℤ) ∣ 2 := by
          have hneg : (p:ℤ) ∣ (u-1)+(-1-u) := dvd_add hd ht
          rw [show (u-1)+(-1-u) = -(2:ℤ) by ring,dvd_neg] at hneg
          exact hneg
        exact notDvd (dvd_mul_of_dvd_left h2 _)
    have hmul : (p:ℤ)^(s+2) ∣ (u+1)*(c*(u-1)) := by
      convert Int.modEq_iff_dvd.mp he using 1
      ring
    exact Int.modEq_iff_dvd.mpr (by
      change (p:ℤ)^(s+2) ∣ -1-u
      rw [show -1-u = -(u+1) by ring,dvd_neg]
      exact (aux.pow_left).dvd_of_dvd_mul_right hmul)

theorem iff_stages (n : ℕ) (ho : Odd n) (c : ℤ) :
    ((chebyshevValue c n).re ≡ 1 [ZMOD n] ∧ (chebyshevValue c n).im ≡ -1 [ZMOD n]) ↔
      ∀ p s : ℕ, p.Prime → p^(s+1) ∣ n → Stage n p s c := by
  constructor
  · intro h p s hp hs
    exact ⟨unit_of_test hp ((dvd_pow_self _ (Nat.succ_ne_zero s)).trans hs) ho h.2,
      local_data n ho c h p s hp hs _ (by simp [Int.ModEq])⟩
  intro h
  have combine (a b : ℤ) (ht : ∀ p s : ℕ, p.Prime → p^(s+1) ∣ n →
      a ≡ b [ZMOD (p:ℤ)^(s+1)]) : a ≡ b [ZMOD n] := by
    rw [Int.modEq_iff_dvd, Int.natCast_dvd]
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hk
    cases k with
    | zero => simp
    | succ k =>
      rw [← Int.natCast_dvd,Nat.cast_pow]
      exact Int.modEq_iff_dvd.mp (ht p k hp hk)
  have pair (p s : ℕ) (hp : p.Prime) (hs : p^(s+1) ∣ n) :=
    recover n p hp ((dvd_pow_self _ (Nat.succ_ne_zero s)).trans hs) c s (h p s hp hs)
      (h p (s-1) hp ((pow_dvd_pow p (by omega : s-1+1 ≤ s+1)).trans hs))
  exact ⟨combine _ _ (fun p s hp hs => (pair p s hp hs).1),
    combine _ _ (fun p s hp hs => (pair p s hp hs).2)⟩

end ChebDigits

theorem OMA.solution : OMA.R_mo_370280_R1_H2_R2.H1 := ChebDigits.iff_stages
