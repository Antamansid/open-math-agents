import OMAReductions.R_oeis_a047704_R1
import Mathlib

/-! A uniform exponent certificate up to 100000 and a hereditary descent.
A least bad core cannot have ANY proper cube quotient admitting five or
fewer positive cubes at ANY level. At its first exceptional level even
the preceding levels cannot have representations by five or fewer cubes.
Zeros in the bounded certificate are discarded before applying the
positive-cube definition. -/

namespace OMA.R_oeis_a047704_R1_H2_R3
open OMA.S_oeis_a047704 Finset

theorem strip {n : ℕ} (hn : 0 < n) (f : Fin 4 → ℕ) (e : n = ∑ i, (f i)^3) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h n := by
  let S := univ.filter (fun i => (f i)^3 ≠ 0)
  have he : n = ∑ i ∈ S, (f i)^3 := e.trans (sum_filter_ne_zero univ).symm
  have pos : 0 < S.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty] at he
    omega
  let u := S.equivFin.symm
  refine ⟨S.card,pos,by simpa using S.card_le_univ,fun j => f (u j),?_,?_⟩
  · intro j
    have h := (mem_filter.mp (u j).property).2
    exact Nat.pos_of_ne_zero (fun hz => h (by simp [hz]))
  · rw [he,← sum_finset_coe]
    exact (Fintype.sum_equiv u (fun j => (f (u j))^3) (fun i => (f i.val)^3)
      (fun _ => rfl)).symm

theorem liftCubes {m d : ℕ} (hd : 1 < d)
    (h : ∃ j k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ isSumOfKCubes k (8^j*m)) :
    ∃ j k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ isSumOfKCubes k (8^j*(d^3*m)) := by
  obtain ⟨j,k,lo,hi,a,pos,eq⟩ := h
  refine ⟨j,k,lo,hi,fun i => d*a i,fun i => Nat.mul_pos (by omega) (pos i),?_⟩
  rw [mul_left_comm,eq,mul_sum]
  simp only [mul_pow]

theorem five {n : ℕ} (h : isSumOfKCubes 5 n)
    (bad : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ¬ isSumOfKCubes k n) : needsFiveCubes n :=
  ⟨h,bad 4 (by decide) le_rfl,bad 3 (by decide) (by decide),
    bad 2 (by decide) (by decide),bad 1 le_rfl (by decide)⟩

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 100000 → ∃ f : Fin 4 → ℕ, 8^9*m = ∑ i, (f i)^3

def H2 : Prop :=
  ∀ m e : ℕ, 100000 < m → ¬ 8 ∣ m → needsFiveCubes (8^e*m) →
    (∀ d c : ℕ, 1 < d → m = d^3*c →
      ∀ j k : ℕ, 1 ≤ k → k ≤ 5 → ¬isSumOfKCubes k (8^j*c)) →
    (∀ j < e, ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬isSumOfKCubes k (8^j*m)) →
    ∃ j k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ isSumOfKCubes k (8^j*m)

theorem main : H1 → H2 → OMA.R_oeis_a047704_R1.H2 := by
  classical
  intro small hard m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro e hm h5
    have mp : 0 < m := Nat.pos_of_ne_zero (fun eq => hm (eq ▸ dvd_zero _))
    by_cases sm : m ≤ 100000
    · obtain ⟨f,eq⟩ := small m mp sm
      obtain ⟨k,lo,hi,rep⟩ := strip (by positivity) f eq
      exact ⟨9,k,lo,hi,rep⟩
    by_contra bad
    have none (j k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 4) (rep : isSumOfKCubes k (8^j*m)) :
        False := bad ⟨j,k,lo,hi,rep⟩
    have some5 : ∃ i : ℕ, isSumOfKCubes 5 (8^i*m) := ⟨e,h5.1⟩
    apply bad
    apply hard m (Nat.find some5) (by omega) hm (five (Nat.find_spec some5) (none _))
    · intro d c hd eq j k lo hi rep
      have cp : 0 < c := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,mul_zero] at eq
        omega
      have lt : c < m := by
        have := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (by decide : 3 ≠ 0) hd) cp
        rwa [one_mul,← eq] at this
      have hc : ¬8 ∣ c := fun dv => hm (eq ▸ dvd_mul_of_dvd_right dv _)
      have failed : ¬ ∃ j k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ isSumOfKCubes k (8^j*c) := by
        intro sol
        apply bad
        rw [eq]
        exact liftCubes hd sol
      by_cases last : k = 5
      · subst k
        exact failed (ih c lt j hc (five rep (fun i l u r => failed ⟨j,i,l,u,r⟩)))
      exact failed ⟨j,k,lo,by omega,rep⟩
    · intro j hj k lo hi rep
      by_cases last : k = 5
      · subst k
        exact Nat.find_min some5 hj rep
      exact none j k lo (by omega) rep

end OMA.R_oeis_a047704_R1_H2_R3
