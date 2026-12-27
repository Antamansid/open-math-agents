import OMAReductions.R_oeis_a338338_R1
import Mathlib

/-! Pairwise coprime left terms at coprime transitions.
A finite family forces coverage up to the smaller of the successor
threshold and a product of least prime divisors. The remaining
question concerns arbitrarily large pairwise coprime families only.
The prime-support observation in the A338338 Desk notes of @minilozio
and @brennanmceachran motivates using coprime transitions. -/

namespace OMA.R_oeis_a338338_R1_H2_R3

open OMA.S_oeis_a338338 Finset

/-- At a coprime transition all primes on the left end their runs. -/
lemma ended {a : ℕ → ℕ} (ha : Valid a) {i p : ℕ} (hi : 1 ≤ i)
    (cut : (a i).Coprime (a (i+1))) (hp : p.Prime) (hd : p ∣ a i) :
    4 ≤ i+1 ∧ p ∣ a (i+1-2) ∧ p ∣ a (i+1-3) := by
  obtain ⟨j,hj,lo,up,d0,d1,d2,_,_⟩ := ha.2.2 p hp i hi hd
  have stop : ¬ p ∣ a (i+1) :=
    fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,d⟩) cut
  have e : i = j+2 := by
    rcases (show i = j ∨ i = j+1 ∨ i = j+2 by omega) with rfl|rfl|e
    · exact (stop d1).elim
    · exact (stop d2).elim
    · exact e
  exact ⟨by omega,by rwa [show i+1-2 = j+1 by omega],by rwa [show i+1-3 = j by omega]⟩

/-- Finite certificate valid for arbitrary sequences with just the
indicated local greediness at the chosen transitions. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (s : Finset ℕ) (x : ℕ), 0 < x →
    (∀ i ∈ s, 1 ≤ i ∧ 1 < a i ∧ x < a (i+1)) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i).Coprime (a j)) →
    (∀ i ∈ s, (∀ j, 1 ≤ j → j ≤ i → a j ≠ x) →
      (a i).Coprime x → a (i+1) ≤ x) →
    x < ∏ i ∈ s, (a i).minFac → ∃ j, 1 ≤ j ∧ j ≤ s.sup id ∧ a j = x

/-- Open combinatorial condition. No size or ordering assumption on
the successors is needed here. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
      (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n - 1) →
        ¬ (4 ≤ n ∧ p ∣ a (n - 2) ∧ p ∣ a (n - 3)) → p ∣ v) →
      (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n - 1) → p ∣ a (n - 2) → p ∣ a (n - 3) → ¬ p ∣ v) →
      a n ≤ v) →
    ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧
      (∀ i ∈ s, 1 ≤ i ∧ 1 < a i ∧ (a i).Coprime (a (i+1))) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i).Coprime (a j))

theorem main : H1 → H2 → OMA.R_oeis_a338338_R1.H2 := by
  intro finite many a ha rule x hx
  obtain ⟨s,size,condition,pairs⟩ := many a ha rule (2*x+1)
  let bad := s.filter (fun i => a (i+1) ≤ x)
  let t := s \ bad
  have bound : bad.card ≤ x+1 := by
    rw [← card_range (x+1)]
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    · intro i hi j hj eq
      exact Nat.succ.inj (ha.2.1 (Set.mem_Ici.mpr (Nat.succ_pos i))
        (Set.mem_Ici.mpr (Nat.succ_pos j)) eq)
  have large : x < t.card := by
    have := card_sdiff_add_card_inter s bad
    have le : (s ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
    unfold t
    omega
  have sub : t ⊆ s := sdiff_subset
  have grow : x < ∏ i ∈ t, (a i).minFac := by
    apply lt_of_lt_of_le (large.trans Nat.lt_two_pow_self)
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact (Nat.minFac_prime (condition i (sub hi)).2.1.ne').two_le
  have terms (i : ℕ) (hi : i ∈ t) : 1 ≤ i ∧ 1 < a i ∧ x < a (i+1) := by
    obtain ⟨h,na⟩ := mem_sdiff.mp hi
    exact ⟨(condition i h).1,(condition i h).2.1,
      lt_of_not_ge (fun small => na (mem_filter.mpr ⟨h,small⟩))⟩
  have localRule (i : ℕ) (hi : i ∈ t) (miss : ∀ j, 1 ≤ j → j ≤ i → a j ≠ x)
      (cop : (a i).Coprime x) : a (i+1) ≤ x := by
    obtain ⟨pos,_,cut⟩ := condition i (sub hi)
    apply rule (i+1) (by omega) x hx (fun j hj lt => miss j hj (by omega))
    · intro p hp _ prev openRun
      exact (openRun (ended ha pos cut hp prev)).elim
    · intro p hp _ prev _ _ d
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,prev,d⟩) cop
  obtain ⟨j,hj,_,e⟩ := finite a t x hx terms
    (fun i hi j hj => pairs i (sub hi) j (sub hj)) localRule grow
  exact ⟨j,hj,e⟩

end OMA.R_oeis_a338338_R1_H2_R3
