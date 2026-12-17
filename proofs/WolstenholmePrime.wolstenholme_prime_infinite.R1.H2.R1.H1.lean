import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1
import Mathlib

/-! Comparing the two pairings of the same binomial product gives a cubic test
without Bernoulli numbers. The pairings use the same indexing as in our
midpoint inverse-square calculation for A007406. -/

namespace CubePair
open Finset WolstenholmePrime

theorem splitProd {A : Type*} [CommMonoid A] (p : ℕ) (odd : p%2 = 1) (f : ℕ → A)
    (d : ℕ) (hd : d=1 ∨ d=2) :
    ∏ i ∈ Icc 1 (p-1), f i =
    ∏ i ∈ Icc 1 ((p-1)/2), (f (d*i)*f (p-d*i)) := by
  let S := Icc 1 ((p-1)/2)
  let a := fun i : ℕ => d*i
  let b := fun i : ℕ => p-d*i
  have cov : Icc 1 (p-1) = S.image a ∪ S.image b := by
    ext x
    simp only [S,a,b,mem_union,mem_image,mem_Icc]
    constructor
    · intro h
      rcases hd with rfl|rfl
      · by_cases u : x ≤ (p-1)/2
        · exact Or.inl ⟨x,by omega,by omega⟩
        · exact Or.inr ⟨p-x,by omega,by omega⟩
      · by_cases u : x%2 = 0
        · exact Or.inl ⟨x/2,by omega,by omega⟩
        · exact Or.inr ⟨(p-x)/2,by omega,by omega⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> rcases hd with rfl|rfl <;> omega
  have dis : Disjoint (S.image a) (S.image b) := by
    rw [disjoint_left]
    intro x h g
    simp only [S,a,b,mem_image,mem_Icc] at h g
    obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨j,hj,hij⟩ := g
    rcases hd with rfl|rfl <;> omega
  have ia : Set.InjOn a S := by
    intro x _ y _ e
    unfold a at e
    rcases hd with rfl|rfl <;> omega
  have ib : Set.InjOn b S := by
    intro x hx y hy e
    unfold b at e
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    rcases hd with rfl|rfl <;> omega
  rw [cov,prod_union dis,prod_image ia,prod_image ib,prod_mul_distrib]



private theorem small {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 0 < i) (lt : i < p) :
    IsUnit (i : ZMod (p^4)) :=
  (ZMod.isUnit_iff_coprime ..).mpr
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi lt)).symm.pow_right _)

private theorem fromOne {A : Type*} [CommMonoid A] (n : ℕ) (f : ℕ → A) :
    ∏ k ∈ Icc 1 n, f k = ∏ j ∈ range n, f (j+1) := by
  symm
  refine prod_bij' (fun j _ => j+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc, mem_range] <;> intros <;> first | omega | trivial

private theorem product {p : ℕ} (hp : p.Prime) :
    ((2*p-1).choose (p-1) : ZMod (p^4)) =
    ∏ i ∈ Icc 1 (p-1), ((p:ZMod (p^4))+i)*(i:ZMod (p^4))⁻¹ := by
  have pos := hp.pos
  have h := Nat.ascFactorial_eq_factorial_mul_choose p (p-1)
  rw [show p+(p-1)=2*p-1 by omega, Nat.ascFactorial_eq_prod_range,
      Nat.factorial_eq_prod_range_add_one] at h
  have e := congrArg (fun x : ℕ => (x:ZMod (p^4))) h
  push_cast at e
  rw [fromOne, prod_mul_distrib]
  calc
    _ = (∏ j ∈ range (p-1), ((j:ZMod (p^4))+1)*(↑(j+1) : ZMod (p^4))⁻¹) *
        ((2*p-1).choose (p-1) : ZMod (p^4)) := by
      rw [prod_eq_one, one_mul]
      intro j hj
      rw [mem_range] at hj
      simpa using ZMod.mul_inv_of_unit _ (small hp (i:=j+1) (by omega) (by omega))
    _ = _ := by
      rw [prod_mul_distrib, mul_right_comm, ← e]
      congr 1
      apply prod_congr rfl
      intro i _
      push_cast
      ring

private theorem expand {R : Type*} [CommRing R] (t : R) (ht : t^4=0)
    (s : Finset ℕ) (f : ℕ → R) :
    ∏ i ∈ s, (1+2*t^2*f i) = 1+2*t^2*∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih]
    linear_combination 4*f i*(∑ j ∈ s, f j)*ht

private theorem pair {M : ℕ} (x t : ZMod M) (hx : IsUnit x) (hy : IsUnit (t-x)) :
    ((t+x)*x⁻¹)*((t+(t-x))*(t-x)⁻¹) = 1+2*t^2*(x⁻¹*(t-x)⁻¹) := by
  calc
    _ = (x*(t-x)+2*t^2)*(x⁻¹*(t-x)⁻¹) := by ring
    _ = _ := by
      rw [add_mul,mul_mul_mul_comm x, ZMod.mul_inv_of_unit _ hx,
        ZMod.mul_inv_of_unit _ hy, one_mul]

private def term {M : ℕ} (t x : ZMod M) := x⁻¹*(t-x)⁻¹

private theorem factor {p : ℕ} (hp : p.Prime) (odd : p%2 = 1) (d : ℕ) (hd : d=1 ∨ d=2) :
    ((2*p-1).choose (p-1) : ZMod (p^4)) - 1 =
    2*(p:ZMod (p^4))^2 * ∑ i ∈ Icc 1 ((p-1)/2), term (p:ZMod (p^4)) ↑(d*i) := by
  have nil : (p:ZMod (p^4))^4 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [product hp,splitProd p odd _ d hd, sub_eq_iff_eq_add', ← expand _ nil]
  apply prod_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  have h : 0 < d*i ∧ d*i < p := by rcases hd with rfl|rfl <;> omega
  have hy := small hp (i:=p-d*i) (by omega) (by omega)
  rw [Nat.cast_sub h.2.le] at hy ⊢
  exact pair _ _ (small hp h.1 h.2) hy

private theorem clear {M : ℕ} (t x : ZMod M) (hx : IsUnit x) (hy : IsUnit (t-x)) :
    (x*(t-x))*term t x = 1 := by
  rw [term,mul_mul_mul_comm,ZMod.mul_inv_of_unit _ hx, ZMod.mul_inv_of_unit _ hy,one_mul]

private theorem diff {M : ℕ} (t x : ZMod M) (nil : t^4=0)
    (hx : IsUnit x) (hy : IsUnit (t-x)) (ha : IsUnit (2*x)) (hb : IsUnit (t-2*x)) :
    4*(2*t^2*term t (2*x))-2*t^2*term t x = t^3*(x⁻¹)^3 := by
  have h := clear t x hx hy
  have g := clear t (2*x) ha hb
  have f : x^3*(x⁻¹)^3=1 := by rw [← mul_pow,ZMod.mul_inv_of_unit _ hx,one_pow]
  apply ((hx.mul hy).mul (ha.mul hb)).mul_left_inj.mp
  linear_combination 8*t^2*(x*(t-x))*g - 2*t^2*(2*x*(t-2*x))*h - 4*t^3*x*f +
    (6*x^3-2*t*x^2)*(x⁻¹)^3*nil

theorem cubic {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    3*(((2*p-1).choose (p-1) : ZMod (p^4))-1) =
    (p:ZMod (p^4))^3 * ∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^4))⁻¹)^3 := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have a := factor hp odd 1 (Or.inl rfl)
  have b := factor hp odd 2 (Or.inr rfl)
  rw [show ∀ x : ZMod (p^4), 3*x=4*x-x by intro x; ring]
  nth_rw 2 [a]
  rw [b, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  have hx := small hp (i:=i) (by omega) (by omega)
  have hy := small hp (i:=p-i) (by omega) (by omega)
  have ha := small hp (i:=2*i) (by omega) (by omega)
  have hb := small hp (i:=p-2*i) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : i ≤ p)] at hy
  rw [Nat.cast_sub (by omega : 2*i ≤ p)] at hb
  rw [one_mul]
  push_cast at ha hb ⊢
  exact diff _ _ (by rw [← Nat.cast_pow,ZMod.natCast_self]) hx hy ha hb

private theorem toField {p : ℕ} (hp : p.Prime) :
    (p:ZMod (p^4))^3 * (∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^4))⁻¹)^3) = 0 ↔
    (∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod p)⁻¹)^3) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let F := ZMod.castHom (show p ∣ p^4 by exact dvd_pow_self _ (by decide)) (ZMod p)
  have lift (z : ZMod (p^4)) : (p:ZMod (p^4))^3*z=0 ↔ F z = 0 := by
    conv => lhs; lhs; rhs; rw [← ZMod.natCast_zmod_val z]
    conv => rhs; lhs; arg 2; rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_zero_iff]
    generalize z.val = m
    rw [show p^4=p^3*p by ring, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 3)]
  rw [lift, map_sum]
  suffices e : (∑ i ∈ Icc 1 ((p-1)/2), F (((i:ZMod (p^4))⁻¹)^3)) =
      ∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod p)⁻¹)^3 by rw [e]
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  have he := congrArg F (ZMod.mul_inv_of_unit _ (small hp (i:=i) hi.1 (by omega)))
  rw [map_mul,map_one,map_natCast] at he
  rw [map_pow,← ZMod.inv_eq_of_mul_eq_one _ _ _ he]

theorem criterion (p : ℕ) (hp : p.Prime) (h : 7 < p) :
    IsWolstenholmePrime p ↔ (∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod p)⁻¹)^3) = 0 := by
  have u : IsUnit (3 : ZMod (p^4)) := by
    simpa using small hp (i:=3) (by omega) (by omega)
  rw [IsWolstenholmePrime, and_iff_right h, and_iff_right hp,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, ← sub_eq_zero,
      ← toField hp, ← cubic hp (by omega)]
  simpa using (u.mul_right_inj (b := ((2*p-1).choose (p-1) : ZMod (p^4))-1) (c:=0)).symm

end CubePair

namespace ShortCube
open Finset WolstenholmePrime
variable {p : ℕ} [Fact p.Prime]

def w (p n i : ℕ) : ZMod p := if i ≤ n then ((i:ZMod p)⁻¹)^3 else 0
def T (p n : ℕ) : ZMod p := ∑ i ∈ Ico 1 p, w p n i

theorem plain {n : ℕ} (h : n < p) :
    T p n = ∑ i ∈ Icc 1 n, ((i:ZMod p)⁻¹)^3 := by
  rw [T]
  simp only [w, ← sum_filter]
  congr 1
  ext i
  simp
  omega

theorem mirror (hp : 7 < p) {n : ℕ} (h : n < p) : T p (p-1-n) = T p n := by
  have inv (i : ℕ) (hi : i ∈ Ico 1 p) : ((↑(p-i):ZMod p)⁻¹)^3 = -((i:ZMod p)⁻¹)^3 := by
    rw [Nat.cast_sub (mem_Ico.mp hi).2.le,ZMod.natCast_self,zero_sub,inv_neg]
    ring
  have rev (f : ℕ → ZMod p) :
      ∑ i ∈ Ico 1 p, f i = ∑ i ∈ Ico 1 p, f (p-i) := by
    symm
    refine sum_bij' (fun i _ => p-i) (fun i _ => p-i) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_Ico] <;> intros <;> first | omega | trivial
  have all : ∑ i ∈ Ico 1 p, ((i:ZMod p)⁻¹)^3 = 0 := by
    have e := rev (fun i => ((i:ZMod p)⁻¹)^3)
    have neg : ∑ i ∈ Ico 1 p, ((↑(p-i):ZMod p)⁻¹)^3 =
        -∑ i ∈ Ico 1 p, ((i:ZMod p)⁻¹)^3 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl inv
    rw [neg] at e
    have two : (2:ZMod p) ≠ 0 := by
      have hh := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) )
      simpa using hh
    exact (mul_eq_zero.mp (show (2:ZMod p)*(∑ i ∈ Ico 1 p, ((i:ZMod p)⁻¹)^3)=0 by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e)).resolve_left two
  rw [T,T, rev (w p n), ← sub_eq_zero, ← sum_sub_distrib, ← all]
  apply sum_congr rfl
  intro i hi
  have := mem_Ico.mp hi
  unfold w
  rw [inv i hi]
  split_ifs <;> first | omega | ring

theorem perm (a n : ℕ) (ha : 0 < a) (lt : a < p) :
    (a:ZMod p)^3 * T p n =
    ∑ i ∈ Ico 1 p, if a*i%p ≤ n then ((i:ZMod p)⁻¹)^3 else 0 := by
  let S := Ico 1 p
  let f (i : ℕ) := a*i%p
  have nz (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff i p).not.mpr (Nat.not_dvd_of_pos_of_lt hi hi')
  have e (i : ℕ) : (f i:ZMod p) = (a:ZMod p)*i := by
    rw [show f i = a*i%p from rfl, ZMod.natCast_mod, Nat.cast_mul]
  have sub : S.image f ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    refine mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_,Nat.mod_lt _ (by omega)⟩
    intro h
    have := e i
    rw [h,Nat.cast_zero] at this
    exact mul_ne_zero (nz _ ha lt) (nz _ h₁ h₂) this.symm
  have inj : Set.InjOn f S := by
    intro i hi j hj hij
    have c := congrArg (fun x : ℕ => (x:ZMod p)) hij
    rw [e,e] at c
    exact ((ZMod.natCast_eq_natCast_iff ..).mp (mul_left_cancel₀ (nz _ ha lt) c)).eq_of_lt_of_lt
      (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
  have cover := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  change _ * (∑ i ∈ S, w p n i) = _
  rw [← cover,sum_image inj, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold w
  rw [e]
  change _ = if f i ≤ n then _ else _
  split_ifs
  · rw [mul_inv_rev, ← mul_pow, mul_left_comm, mul_inv_cancel₀ (nz _ ha lt),mul_one]
  · rw [mul_zero]

theorem twice (hp : 7 < p) (b : ℕ) (hb : b=2 ∨ b=3) :
    8*T p (p/b) = T p (p/(2*b)) + T p ((p+p/b)/2) - T p (p/2) := by
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have g := perm (p:=p) 2 (p/b) (by omega) (by omega)
  norm_num at g
  rw [g, T, T, T, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_Ico] at hi
  unfold w
  by_cases h : 2*i < p
  · rw [Nat.mod_eq_of_lt h]
    rcases hb with rfl|rfl <;> split_ifs <;> first | omega | ring
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*i), Nat.mod_eq_of_lt (by omega : 2*i-p < p)]
    rcases hb with rfl|rfl <;> split_ifs <;> first | omega | ring

set_option maxHeartbeats 800000 in
theorem triple (hp : 7 < p) :
    27*T p (p/2) = T p (p/6) + T p (p/2) - T p (p/3) +
      T p (5*p/6) - T p (2*p/3) := by
  have nd : p%3 ≠ 0 := by
    intro e
    have := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have g := perm (p:=p) 3 (p/2) (by omega) (by omega)
  norm_num at g
  rw [g, T, T, T, T, T, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_Ico] at hi
  unfold w
  by_cases h : 3*i < p
  · rw [Nat.mod_eq_of_lt h, if_pos (by omega : i ≤ p/2), if_pos (by omega : i ≤ p/3),
        if_pos (by omega : i ≤ 5*p/6), if_pos (by omega : i ≤ 2*p/3)]
    split_ifs <;> first | omega | ring
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 3*i),if_neg (by omega : ¬ i ≤ p/6),
    if_neg (by omega : ¬ i ≤ p/3)]
  by_cases h₂ : 3*i-p < p
  · rw [Nat.mod_eq_of_lt h₂,if_pos (by omega : i ≤ 5*p/6),if_pos (by omega : i ≤ 2*p/3)]
    split_ifs <;> first | omega | ring
  have nd₂ : (2*p)%3 ≠ 0 := by
    intro e
    exact nd (Nat.mod_eq_zero_of_dvd ((Nat.prime_three.dvd_mul.mp
      (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide)))
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 3*i-p),Nat.mod_eq_of_lt (by omega : 3*i-p-p < p),
    if_neg (by omega : ¬ i ≤ p/2),if_neg (by omega : ¬ i ≤ 2*p/3)]
  split_ifs <;> first | omega | ring

theorem relation (hp : 7 < p) :
    12*(T p (p/4) - T p (p/6)) + 126*T p (p/2) = 0 := by
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have nd : p%3 ≠ 0 := by
    intro e
    have := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have r : p%6=1 ∨ p%6=5 := by
    have := Nat.mod_mod_of_dvd p (show 2 ∣ 6 by decide)
    have := Nat.mod_mod_of_dvd p (show 3 ∣ 6 by decide)
    omega
  have a := twice hp 2 (Or.inl rfl)
  have b := twice hp 3 (Or.inr rfl)
  have c := triple hp
  norm_num at a b
  rw [show (p+p/2)/2=p-1-p/4 by rcases r with r|r <;> omega, mirror hp (by omega)] at a
  rw [show (p+p/3)/2=p-1-p/3 by rcases r with r|r <;> omega, mirror hp (by omega)] at b
  rw [show 5*p/6=p-1-p/6 by rcases r with r|r <;> omega, show 2*p/3=p-1-p/3 by rcases r with r|r <;> omega,
      mirror hp (by omega), mirror hp (by omega)] at c
  linear_combination -6*a - 2*b + 7*c

theorem short (p : ℕ) (pr : p.Prime) (hp : 7 < p) :
    IsWolstenholmePrime p ↔ ∑ i ∈ Ioc (p/6) (p/4), ((i:ZMod p)⁻¹)^3 = 0 := by
  let : Fact p.Prime := ⟨pr⟩
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have h := relation hp
  have ne (k : ℕ) (h₁ : 0 < k) (h₂ : k < p) : (k : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff k p).not.mpr (Nat.not_dvd_of_pos_of_lt h₁ h₂)
  have a : (12 : ZMod p) ≠ 0 := by
    have hh := mul_ne_zero (ne 2 (by omega) (by omega)) (ne 6 (by omega) (by omega))
    norm_num at hh
    exact hh
  have b : (126 : ZMod p) ≠ 0 := by
    have hh := mul_ne_zero (ne 6 (by omega) (by omega))
      (mul_ne_zero (ne 3 (by omega) (by omega)) (ne 7 (by omega) (by omega)))
    norm_num at hh
    exact hh
  have e : T p (p/4) - T p (p/6) = ∑ i ∈ Ioc (p/6) (p/4), ((i:ZMod p)⁻¹)^3 := by
    rw [plain (by omega),plain (by omega),sub_eq_iff_eq_add', ← sum_union]
    · congr 1
      ext i
      simp
      omega
    · rw [disjoint_left]
      simp only [mem_Icc,mem_Ioc]
      intros
      omega
  rw [CubePair.criterion p pr hp, show (p-1)/2=p/2 by omega, ← plain (by omega),← e]
  constructor
  · intro h₁
    rw [h₁,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left a
  · intro h₁
    rw [h₁,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left b

end ShortCube

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1.H1 := ShortCube.short
