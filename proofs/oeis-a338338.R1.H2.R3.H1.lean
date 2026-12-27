import OMAReductions.R_oeis_a338338_R1_H2_R3
import Mathlib

/-! A missing value must pay a different prime factor for every
pairwise coprime left term whose successor exceeds that value. -/

open Finset
namespace CutCoverage

private lemma joint {f : ℕ → ℕ} {x : ℕ} (s : Finset ℕ)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (each : ∀ i ∈ s, f i ∣ x) : (∏ i ∈ s, f i) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub := subset_insert i s
    have hc : (∏ j ∈ s, f j).Coprime (f i) := by
      apply Nat.Coprime.prod_left
      intro j hj
      exact cop j (sub hj) i (mem_insert_self _ _) (fun e => hi (e ▸ hj))
    rw [prod_insert hi]
    exact hc.symm.mul_dvd_of_dvd_of_dvd (each i (mem_insert_self _ _))
      (ih (fun u hu v hv => cop u (sub hu) v (sub hv)) (fun j hj => each j (sub hj)))

end CutCoverage

theorem OMA.solution : OMA.R_oeis_a338338_R1_H2_R3.H1 := by
  intro a s x hx terms pairs greedy size
  by_contra miss
  let f := fun i => Nat.gcd (a i) x
  have multiple : (∏ i ∈ s, f i) ∣ x := by
    refine CutCoverage.joint s ?_ (fun i _ => Nat.gcd_dvd_right _ _)
    intro i hi j hj ne
    exact Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      (pairs i hi j hj ne)
  apply size.not_ge
  refine le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) ?_) (Nat.le_of_dvd hx multiple)
  intro i hi
  apply Nat.minFac_le_of_dvd _ (Nat.gcd_dvd_left _ _)
  have no : ¬ (a i).Coprime x := by
    intro c
    apply (terms i hi).2.2.not_ge
    apply greedy i hi _ c
    intro j hj le eq
    exact miss ⟨j,hj,le.trans (Finset.le_sup (f := id) hi),eq⟩
  have pos : 0 < (a i).gcd x := Nat.gcd_pos_of_pos_right _ hx
  rw [Nat.coprime_iff_gcd_eq_one] at no
  omega
