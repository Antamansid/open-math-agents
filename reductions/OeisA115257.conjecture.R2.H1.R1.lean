import OMAReductions.R_OeisA115257_conjecture_R2

/-!
For n=3^r with r positive and even, the order of 9 modulo 2n+1
can yield an irreducible reduction mod 3. This needs r modular cubings,
without constructing a polynomial of degree n. The other indices and
the cases with a shorter orbit remain open.
-/
namespace OMA.R_OeisA115257_conjecture_R2_H1_R1
open Polynomial

def H1 : Prop := ∀ r : ℕ, 0 < r → Even r →
    orderOf (9 : ZMod (2*3^r+1)) = 3^r →
    ((Nat.centralBinom (3^r) : ZMod 3)^2 = 1) ∧
    Irreducible (∑ k ∈ Finset.range (3^r+1),
      C ((k.centralBinom : ZMod 3)^2) * X^k)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    (¬ ∃ r : ℕ, 0 < r ∧ Even r ∧ n = 3^r ∧ orderOf (9 : ZMod (2*3^r+1)) = 3^r) →
    ∀ d : ℕ, 0 < d → d ≤ n/2 → ∃ p : ℕ, p.Prime ∧
      ∀ g : (ZMod p)[X], g.Monic → g.natDegree = d →
        ¬ g ∣ (∑ k ∈ Finset.range (n+1),
          C (((n-k).centralBinom : ℤ)^2) * X^k).map (Int.castRingHom (ZMod p))

-- Reversal argument of @perturbedmuffin in R2, specialized to F_3.
private theorem irreducible_of_reverse {f : (ZMod 3)[X]} (h0 : f.coeff 0 ≠ 0)
    (hirr : Irreducible f.reverse) : Irreducible f := by
  rw [irreducible_iff] at hirr ⊢
  constructor
  · intro hu
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    rw [he, reverse_C] at hirr
    exact hirr.1 (isUnit_C.mpr (IsUnit.mk0 _ h0))
  · intro a b hab
    have h0' : a.coeff 0 * b.coeff 0 ≠ 0 := by rwa [hab, mul_coeff_zero] at h0
    have ha : a.coeff 0 ≠ 0 := left_ne_zero_of_mul h0'
    have hb : b.coeff 0 ≠ 0 := right_ne_zero_of_mul h0'
    have hh : f.reverse = a.reverse * b.reverse := by rw [hab, reverse_mul_of_domain]
    rcases hirr.2 hh with h | h
    · left
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr ha), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ ha
    · right
      have hdeg := natDegree_eq_zero_of_isUnit h
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hb), Nat.sub_zero] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, isUnit_C]
      exact IsUnit.mk0 _ hb

private theorem coeffs {R : Type} [Semiring R] (n i : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.range (n+1), C (f k)*X^k).coeff i = if i ≤ n then f i else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R2.H1 := by
  intro h1 h2 n hn d hd hd'
  by_cases test : ∃ r : ℕ, 0 < r ∧ Even r ∧ n = 3^r ∧ orderOf (9 : ZMod (2*3^r+1)) = 3^r
  · obtain ⟨r,hr,he,eq,ho⟩ := test
    obtain ⟨hmon,hir⟩ := h1 r hr he ho
    rw [← eq] at hir hmon
    let F : (ZMod 3)[X] := (∑ k ∈ Finset.range (n+1),
        C (((n-k).centralBinom : ℤ)^2)*X^k).map (Int.castRingHom (ZMod 3))
    have cf (i : ℕ) : F.coeff i = if i ≤ n then ((n-i).centralBinom : ZMod 3)^2 else 0 := by
      unfold F
      rw [coeff_map,coeffs n i (fun k => ((n-k).centralBinom : ℤ)^2)]
      split <;> simp
    have top : F.coeff n = 1 := by simp [cf,Nat.centralBinom]
    have deg : F.natDegree = n := by
      apply le_antisymm
      · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [cf,if_neg (by omega)]
      · exact le_natDegree_of_ne_zero (by rw [top]; exact one_ne_zero)
    have hm : F.Monic := by rw [Monic,leadingCoeff,deg,top]
    have rev : F.reverse = ∑ k ∈ Finset.range (n+1), C ((k.centralBinom : ZMod 3)^2)*X^k := by
      ext i
      rw [coeff_reverse,deg,cf,coeffs n i (fun k => (k.centralBinom : ZMod 3)^2)]
      by_cases hi : i ≤ n
      · rw [revAt_le hi,if_pos (by omega),if_pos hi,Nat.sub_sub_self hi]
      · rw [revAt_eq_self_of_lt (by omega),if_neg hi,if_neg hi]
    rw [← rev] at hir
    have hf : F.coeff 0 ≠ 0 := by
      intro hz
      have hh := congrArg (fun G : (ZMod 3)[X] => G.coeff n) rev
      rw [coeff_reverse,deg,revAt_le le_rfl,Nat.sub_self,hz,
        coeffs n n (fun k => (k.centralBinom : ZMod 3)^2),if_pos le_rfl] at hh
      exact zero_ne_one (hh.trans hmon)
    have hne : F ≠ 1 := by intro hf'; rw [hf',natDegree_one] at deg; omega
    refine ⟨3,by decide,?_⟩
    intro g hg hg'
    apply (hm.irreducible_iff_lt_natDegree_lt hne).mp (irreducible_of_reverse hf hir) g hg
    rw [Finset.mem_Ioc,deg,hg']
    exact ⟨hd,hd'⟩
  · exact h2 n hn test d hd hd'

end OMA.R_OeisA115257_conjecture_R2_H1_R1
