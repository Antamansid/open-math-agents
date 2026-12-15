import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

/-!
For a window of length 16L the small squares account for at most 9L-4
positions. Above 2L a prime square cannot cover two positions once L ≥ 4.
It thus suffices to exclude a concentration of 7L+4 distinct large primes
hitting distinct positions.
-/
namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1
open scoped Classical
open Finset Erdos208.erdos208

def H1 : Prop := ∀ x L : ℕ, 1 ≤ L →
    ((Ioc x (x+16*L)).filter (fun y => ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧ p*p ∣ y)).card + 4 ≤ 9*L

def H2 : Prop := ∀ x L : ℕ, 4 ≤ L → ∀ A ⊆ Ioc x (x+16*L),
    (∀ y ∈ A, ∃ p : ℕ, p.Prime ∧ 2*L < p ∧ p*p ∣ y) →
    ∃ g : ℕ → ℕ, Set.InjOn g ↑A ∧
      ∀ y ∈ A, (g y).Prime ∧ 2*L < g y ∧ g y*g y ∣ y

/-- Remaining short-interval concentration estimate. -/
def H3 : Prop := ∃ C X : ℕ, 0 < C ∧ ∀ x : ℕ, X ≤ x →
    let L := C * Nat.log 2 x
    ∀ A ⊆ Ioc x (x+16*L), ∀ g : ℕ → ℕ, Set.InjOn g ↑A →
      (∀ y ∈ A, (g y).Prime ∧ 2*L < g y ∧ g y*g y ∣ y) → A.card < 7*L+4

theorem main : H1 → H2 → H3 → OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H2 := by
  rintro small distinct ⟨C,X,pos,big⟩
  have inf : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
    Nat.infinite_setOfPred_prime.mono (by
      intro p hp
      exact (Nat.prime_iff.mp hp).squarefree)
  have mono : StrictMono s := Nat.nth_strictMono inf
  refine ⟨16*C,max 16 X,?_⟩
  intro n hn
  let x := s n
  let L := C * Nat.log 2 x
  have nx : n ≤ x := mono.id_le n
  have l4 : 4 ≤ L := by
    have H := Nat.log_mono_right (b := 2) (show 2^4 ≤ x by omega)
    rw [Nat.log_pow (by decide)] at H
    exact H.trans (Nat.le_mul_of_pos_left _ pos)
  rw [mul_assoc]
  change s (n+1) ≤ x + 16*L
  by_contra! gap
  let I := Ioc x (x+16*L)
  let S := I.filter (fun y => ∃ p : ℕ, p.Prime ∧ p ≤ 2*L ∧ p*p ∣ y)
  have size : S.card + 4 ≤ 9*L := small x L (by omega)
  have hits (y) (hy : y ∈ I \ S) : ∃ p : ℕ, p.Prime ∧ 2*L < p ∧ p*p ∣ y := by
    obtain ⟨hy,hs⟩ := mem_sdiff.mp hy
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hy
    have bad : ¬ Squarefree y := by
      intro sf
      obtain ⟨j,_,hj⟩ := Nat.exists_lt_card_nth_eq sf
      change s j = y at hj
      have nj := mono.lt_iff_lt.mp (show s n < s j by rw [hj];exact lo)
      have := mono.monotone (show n+1 ≤ j by omega)
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p,hp,dvd⟩ := bad
    exact ⟨p,hp,lt_of_not_ge (fun le => hs (mem_filter.mpr ⟨hy,p,hp,le,dvd⟩)),dvd⟩
  obtain ⟨g,inj,props⟩ := distinct x L l4 (I \ S) sdiff_subset hits
  have bound : (I \ S).card < 7*L+4 := big x (by omega) _ sdiff_subset g inj props
  have card : (I \ S).card + S.card = I.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have len : I.card = 16*L := by simp [I]
  omega

end OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1
