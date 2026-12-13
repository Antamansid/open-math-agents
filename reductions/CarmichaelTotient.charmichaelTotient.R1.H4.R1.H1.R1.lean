import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1
import Mathlib

/-! A quantitative barrier for the exact 3-adic valuation two branch.
H1 and H2 certify forced prime squares on disjoint sides of a
fixed prime cutoff. This keeps verification of the two collections
independent. H3 concerns the remaining unbounded range only. -/
namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H1_R1
open CarmichaelTotient


open Finset Nat

theorem ratio (F : Finset ℕ) (p : ∀ i ∈ F, 2 ≤ i) :
    (∏ i ∈ F, i) ≤ (F.card+1)*∏ i ∈ F, (i-1) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a F gt ih =>
    have pa := p a (mem_insert_self _ _)
    have h : ∀ i ∈ F, 2 ≤ i := fun i m => p i (mem_insert_of_mem m)
    have sub : F ⊆ Ico 2 a := fun i m => mem_Ico.mpr ⟨h i m,gt i m⟩
    have le := card_le_card sub
    rw [Nat.card_Ico] at le
    have g : a*(F.card+1) ≤ (F.card+1+1)*(a-1) := by
      have z : a= a-1+1 := by omega
      conv_lhs => lhs;rw [z]
      nlinarith [show F.card+1 ≤ a-1 by omega]
    have fresh : a ∉ F := fun m => lt_irrefl _ (gt a m)
    rw [prod_insert fresh,card_insert_of_notMem fresh,prod_insert fresh]
    apply (Nat.mul_le_mul_left _ (ih h)).trans
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ g

theorem mass (n : ℕ) : n ≤ (n.primeFactors.card+1)*n.totient := by
  have two (i) (m : i ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors m).two_le
  have p : 0 < ∏ i ∈ n.primeFactors,(i-1) :=
    prod_pos fun i hi => by have := two i hi;omega
  apply le_of_mul_le_mul_right _ p
  rw [← Nat.totient_mul_prod_primeFactors,Nat.mul_assoc (n.primeFactors.card+1),
    Nat.mul_left_comm (n.primeFactors.card+1)]
  exact Nat.mul_le_mul_left _ (ratio _ two)

theorem sparse {n : ℕ} (p : 0<n) :
    10^(2*(n.primeFactors.card-100)) ≤ n := by
  let F := n.primeFactors.filter (fun i => 100 ≤ i)
  have size : n.primeFactors.card-100 ≤ F.card := by
    have sub : n.primeFactors ⊆ range 100 ∪ F := by
      intro i h
      by_cases t : i<100
      · exact mem_union_left _ (mem_range.mpr t)
      exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at le
    omega
  calc
    _ ≤ 10^(2*F.card) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ size)
    _ = ∏ _i ∈ F, (100:ℕ) := by rw [pow_mul,prod_const];rfl
    _ ≤ ∏ i ∈ F, i := prod_le_prod (by intros;omega) (fun i h => (mem_filter.mp h).2)
    _ ≤ ∏ i ∈ n.primeFactors, i := Nat.le_of_dvd
      (prod_pos fun i h => (Nat.prime_of_mem_primeFactors h).pos)
      (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) (filter_subset _ _))
    _ ≤ n := Nat.le_of_dvd p (Nat.prod_primeFactors_dvd n)

theorem barrier {n d : ℕ} (small : d ≤ 1900000) (large : 10^(d+6)<n) :
    10^d < n.totient := by
  by_contra! h
  have le := (mass n).trans (Nat.mul_le_mul_left _ h)
  let m := n.primeFactors.card
  by_cases few : m+1 ≤ 10^6
  · rw [add_comm,pow_add] at large
    exact large.not_ge (le.trans (Nat.mul_le_mul_right _ few))
  have gap (t : ℕ) (ht : 1000000 ≤ t) : (t+1)*10^d < 10^(2*(t-100)) := by
    induction t,ht using Nat.le_induction with
    | base =>
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 1000000+1 < 10^7)
        (by positivity : 0 < 10^d))
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    | succ t ht ih =>
      rw [show 2*(t+1-100)=2*(t-100)+2 by omega,pow_add]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 10^2))
      rw [Nat.mul_right_comm (t+1)]
      exact Nat.mul_le_mul_right _ (by omega)
  exact (gap m (by omega)).not_ge ((sparse (lt_trans (by positivity) large)).trans le)


def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 36∣n → 49∣n → 1849∣n → ¬ 27∣n → 169∣n → 6241∣n → 24649∣n →
    ¬ CarmichaelTotientFor n →
    ∃ z : ℕ, z ∣ n ∧ 10^538683 < z ∧ ∀ p : ℕ, p.Prime → p∣z →
      p ≤ 6819970080955230197718854557127735256538841415805445149679692444033310504409606736639

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 36∣n → 49∣n → 1849∣n → ¬ 27∣n → 169∣n → 6241∣n → 24649∣n →
    ¬ CarmichaelTotientFor n →
    ∃ z : ℕ, z ∣ n ∧ 10^634597 < z ∧ ∀ p : ℕ, p.Prime → p∣z →
      6819970080955230197718854557127735256538841415805445149679692444033310504409606736639 < p

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 36∣n → 49∣n → 1849∣n → ¬ 27∣n → 169∣n → 6241∣n → 24649∣n →
    10^1173274 < n.totient → CarmichaelTotientFor n

theorem main : H1 → H2 → H3 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1.H1 := by
  intro small large tail n hn a b c h27 d e f
  by_contra no
  obtain ⟨x,dx,lx,hx⟩ := small n hn a b c h27 d e f no
  obtain ⟨y,dy,ly,hy⟩ := large n hn a b c h27 d e f no
  have cop : x.Coprime y := by
    by_contra fail
    obtain ⟨p,hp,i,j⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    exact (hy p hp j).not_ge (hx p hp i)
  apply no
  apply tail n hn a b c h27 d e f
  apply barrier (d:=1173274) (by decide)
  change 10^1173280 < n
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd hn (cop.mul_dvd_of_dvd_of_dvd dx dy))
  rw [show 1173280 = 538683 + 634597 by decide,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt lx ly

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H1_R1

