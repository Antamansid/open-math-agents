import OMAReductions.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1

import Mathlib

/-! Completing a finite admissible pattern to force prescribed composite translates. -/
namespace ForceGaps
open Finset
theorem large (A : Finset ℕ) (p : ℕ) (hp : A.card < p) :
    ∃ r < p, ∀ a ∈ A, a % p ≠ r := by
  obtain ⟨r,h,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image (fun a => a%p)).card < (range p).card by rw [card_range];exact card_image_le.trans_lt hp)
  exact ⟨r,mem_range.mp h,fun a ha eq => ne (mem_image.mpr ⟨a,ha,eq⟩)⟩

def Ad (A : Finset ℕ) := ∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ A, a%p ≠ r

theorem single (A : Finset ℕ) (L e : ℕ) (zero : 0 ∈ A) (miss : e ∉ A)
    (ad : Ad A) : ∃ C : Finset ℕ, A ⊆ C ∧ Ad C ∧
      (∀ a ∈ C, a ≤ L → a ∈ A) ∧
      ∃ q : ℕ, q.Prime ∧ L < q ∧ ∀ x : ℕ, (∀ a ∈ C, (x+a).Prime) → q ∣ x+e := by
  obtain ⟨q,big,prime⟩ := Nat.exists_infinite_primes (L+e+A.sup id+A.card+1)
  let : Fact q.Prime := ⟨prime⟩
  let S := (range (2*q+1)).filter (fun p => p.Prime ∧ p ≠ q)
  let D := ∏ p ∈ S, p
  have nd : ¬ q ∣ D := by
    intro h
    obtain ⟨p,hp,d⟩ := (prime.prime.dvd_finsetProd_iff (fun a => a)).mp h
    obtain ⟨_,P,ne⟩ := mem_filter.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq prime P).mp d).symm
  have pos : 0 < D := Nat.pos_of_ne_zero (fun eq => nd (by rw [eq];simp))
  let f := fun j => D * (2*q+j)
  let T := ((range q).image f).filter (fun y => y%q ≠ e)
  let C := A ∪ T
  have far (y) (hy : y ∈ T) : q < y := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact lt_of_lt_of_le (by omega : q < 2*q+j) (Nat.le_mul_of_pos_left _ pos)
  have avoid (a) (ha : a ∈ C) : a%q ≠ e := by
    rcases mem_union.mp ha with ha|ha
    · have h : a ≤ A.sup id := le_sup (f := id) ha
      rw [Nat.mod_eq_of_lt (by omega : a < q)]
      exact fun he => miss (he ▸ ha)
    exact (mem_filter.mp ha).2
  refine ⟨C,subset_union_left,?_,?_,?_⟩
  · intro p hp
    by_cases eq : p = q
    · subst p;exact ⟨e,by omega,avoid⟩
    by_cases gt : 2*q < p
    · apply large
      have t : T.card ≤ q := (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
      exact (card_union_le A T).trans_lt (by omega)
    have div : p ∣ D := dvd_prod_of_mem (fun r => r)
      (show p ∈ S from mem_filter.mpr ⟨mem_range.mpr (by omega),hp,eq⟩)
    obtain ⟨r,hr,h⟩ := ad p hp
    refine ⟨r,hr,?_⟩
    intro a ha
    rcases mem_union.mp ha with ma|mt
    · exact h a ma
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp mt).1
    have d : p ∣ f j := dvd_mul_of_dvd_left div _
    rw [Nat.mod_eq_zero_of_dvd d]
    simpa using h 0 zero
  · intro a ha le
    rcases mem_union.mp ha with h|h
    · exact h
    have := far a h
    omega
  refine ⟨q,prime,by omega,?_⟩
  intro x primes
  have dv : (D : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff D q).mp nd
  let j := (-(x:ZMod q)/(D:ZMod q)).val
  have hj : j < q := ZMod.val_lt _
  have divides : q ∣ x+f j := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold f j
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_self]
    simp [mul_div_cancel₀ _ dv]
  have target : f j % q = e := by
    by_contra ne
    have mem : f j ∈ T := mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩,ne⟩
    have lt := far _ mem
    have P := primes _ (mem_union.mpr (Or.inr mem))
    have := (Nat.dvd_prime P).mp divides
    have := prime.two_le
    omega
  have dv' : q ∣ x+e := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← target,Nat.mod_mod,← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd divides
  exact dv'

theorem extend : ∀ (A E : Finset ℕ) (B : ℕ), 0 ∈ A → Disjoint A E →
    (∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ A, a%p ≠ r) →
    ∃ C : Finset ℕ, A ⊆ C ∧ (∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ C, a%p ≠ r) ∧
      ∀ x : ℕ, (∀ a ∈ C, (x+a).Prime) → ∀ e ∈ E, B < x+e ∧ ¬ (x+e).Prime := by
  intro A E B
  induction E using Finset.induction_on generalizing A with
  | empty => exact fun _ _ ad => ⟨A,Subset.rfl,ad,by simp⟩
  | @insert e E ne ih =>
    intro zero dis ad
    let L := B+e+E.sup id
    have le : B+e ≤ L := by unfold L;omega
    have miss : e ∉ A := fun he => disjoint_left.mp dis he (mem_insert_self _ _)
    obtain ⟨C,AC,ca,keep,q,prime,hq,force⟩ := single A L e zero miss ad
    have eC : e ∉ C := fun he => miss (keep e he (by omega))
    obtain ⟨D,CD,da,keep',p,_,hp,force'⟩ := single C q e (AC zero) eC ca
    have rest : Disjoint D E := by
      apply disjoint_left.mpr
      intro t ht mem
      have l : t ≤ E.sup id := le_sup (f := id) mem
      have u : t ≤ L := by unfold L;omega
      have ha := keep t (keep' t ht (by omega)) u
      exact disjoint_left.mp dis ha (mem_insert_of_mem mem)
    obtain ⟨F,DF,good,all⟩ := ih D (CD (AC zero)) rest da
    refine ⟨F,AC.trans (CD.trans DF),good,?_⟩
    intro x P a ha
    rcases mem_insert.mp ha with rfl|aE
    · have hD : ∀ a ∈ D, (x+a).Prime := fun a hm => P a (DF hm)
      have V := force' x hD
      have U := force x (fun a h => hD a (CD h))
      have neq : a ≠ 0 := by intro eq;subst a;contradiction
      have T := Nat.le_of_dvd (by omega : 0 < x+a) V
      refine ⟨by omega,?_⟩
      intro H
      have := (Nat.dvd_prime H).mp U
      have := prime.two_le
      omega
    exact all x P a aE

end ForceGaps

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_general_case_R1_H2_R1.H2 := ForceGaps.extend
