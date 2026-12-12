import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1

/-! The Frobenius defect of an integer translate dies on raising to n
in characteristic dividing a prime power divisor of n. -/
namespace PopovychLift
open Polynomial
variable {A : Type} [CommRing A] {p : ℕ}

theorem fresh (hp : p.Prime) (x y : A) :
    (p:A) ∣ (x+y)^p - (x^p+y^p) := by
  have h := add_pow_prime_pow_eq hp x y 1
  rw [pow_one] at h
  rw [h,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem liftStep (hp : p.Prime) (x y : A) (m : ℕ) (hm : 1 ≤ m)
    (h : (p:A)^m ∣ x-y) : (p:A)^(m+1) ∣ x^p-y^p := by
  have f := add_pow_prime_pow_eq hp y (x-y) 1
  rw [pow_one,show y+(x-y)=x by ring] at f
  have e : (p:A)^(m+1) ∣ (x-y)^p :=
    dvd_trans (pow_dvd_pow _ (show m+1 ≤ m*p by nlinarith [hp.two_le]))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h p)
  rw [f,add_assoc,add_sub_cancel_left]
  refine dvd_add e (dvd_mul_of_dvd_left ?_ _)
  rw [pow_succ',mul_assoc]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right h _)

theorem kill (hp : p.Prime) {n e : ℕ} (dv : p^e ∣ n) (zero : (p:A)^e = 0)
    {x y : A} (h : (p:A) ∣ x-y) : x^n = y^n := by
  have aux (k : ℕ) : (p:A)^(k+1) ∣ x^(p^k)-y^(p^k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ p,pow_mul,pow_mul]
      exact liftStep hp _ _ _ (by omega) ih
  have ht := aux e
  rw [pow_succ,zero,zero_mul,zero_dvd_iff,sub_eq_zero] at ht
  obtain ⟨k,rfl⟩ := dv
  rw [pow_mul,pow_mul,ht]

theorem minus (hp : p.Prime) (x : A) :
    (p:A) ∣ (x-1)^p - (x^p-1) := by
  have f := fresh hp (x-1) 1
  rw [sub_add_cancel,one_pow] at f
  rw [show (x-1)^p - (x^p-1) = -(x^p-((x-1)^p+1)) by ring]
  exact dvd_neg.mpr f

theorem plus (hp : p.Prime) (x : A) :
    (p:A) ∣ (x+2)^p - (x^p+2) := by
  have f := fresh hp (x+1) 1
  have e := fresh hp x 1
  rw [one_pow] at f e
  rw [show (x+2)^p-(x^p+2) =
    ((x+1+1)^p-((x+1)^p+1)) + ((x+1)^p-(x^p+1)) by rw [show x+2=x+1+1 by ring]; ring]
  exact dvd_add f e

theorem localTest : ∀ (n r p e : ℕ), 2 ≤ r → n.gcd r = 1 → p.Prime → p^e ∣ n →
    let R := Polynomial (ZMod (n))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    let R := Polynomial (ZMod (p^e))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ p) = Ideal.Quotient.mk I (X ^ p - 1) ∧
    Ideal.Quotient.mk I ((X + 2) ^ p) = Ideal.Quotient.mk I (X ^ p + 2) := by
  intro n r p e hr gcd hp dv
  dsimp only
  intro neg pos
  let R := Polynomial (ZMod (p^e))
  let I : Ideal R := Ideal.span ({X^r-1} : Set R)
  let π := Ideal.Quotient.mk I
  let z := π X
  have zr : z^r = 1 := by
    have h : π (X^r-1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rwa [map_sub,map_pow,map_one,sub_eq_zero] at h
  have zero : (p : R ⧸ I)^e = 0 := by
    have eq := congrArg (π.comp C) (CharP.cast_eq_zero (ZMod (p^e)) (p^e))
    rwa [map_natCast,map_zero,Nat.cast_pow] at eq
  let c := (π.comp C).comp (ZMod.castHom dv (ZMod (p^e)))
  have test (u : R ⧸ I) (hu : u^r = 1) :
      (u-1)^n = u^n-1 ∧ (u+2)^n = u^n+2 := by
    let F := eval₂RingHom c u
    have fx : F X = u := eval₂_X _ _
    have applyEq (a b : Polynomial (ZMod n))
        (h : Ideal.Quotient.mk (Ideal.span ({X^r-1} : Set (Polynomial (ZMod n)))) a =
          Ideal.Quotient.mk (Ideal.span ({X^r-1} : Set (Polynomial (ZMod n)))) b) :
        F a = F b := by
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
      have t := congrArg F hw
      rwa [map_sub,map_mul,map_sub,map_pow,fx,hu,map_one,sub_self,zero_mul,sub_eq_zero] at t
    constructor
    · simpa only [map_pow,map_sub,map_one,fx] using applyEq _ _ neg
    · simpa only [map_pow,map_add,map_ofNat,fx] using applyEq _ _ pos
  obtain ⟨m,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime (show n.Coprime r from gcd) hr
  let x := z^m
  have xr : x^r = 1 := by unfold x; rw [← pow_mul,mul_comm,pow_mul,zr,one_pow]
  have xn : x^n = z := by
    have eq : n*m ≡ 1 [MOD r] := inv.trans (Nat.mod_eq_of_lt hr).symm
    unfold x
    rw [← pow_mul,mul_comm,pow_eq_pow_of_modEq eq zr,pow_one]
  have xpr : (x^p)^r = 1 := by rw [← pow_mul,mul_comm,pow_mul,xr,one_pow]
  have commute (y : R ⧸ I) : (y^n)^p = (y^p)^n := by rw [← pow_mul,← pow_mul,mul_comm]
  change π ((X-1)^p) = π (X^p-1) ∧ π ((X+2)^p) = π (X^p+2)
  simp only [map_pow,map_sub,map_add,map_ofNat,map_one]
  change (z-1)^p = z^p-1 ∧ (z+2)^p = z^p+2
  rw [← xn]
  constructor
  · rw [← (test x xr).1,commute,kill hp dv zero (minus hp x),(test _ xpr).1,commute x]
  · rw [← (test x xr).2,commute,kill hp dv zero (plus hp x),(test _ xpr).2,commute x]

end PopovychLift

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1.H1 := by
  exact PopovychLift.localTest

