import OMAReductions.R_oeis_a356851_R1

/-! Replace surjectivity by a local run extension question.
The first prime divisor arrival has a quadratic deadline.
The second condition asks only for some extendible occurrence
of a run length which is already attained. -/

namespace OMA.R_oeis_a356851_R1_H2_R1
open OMA.S_oeis_a356851 OMA.R_oeis_a356851_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k ≤ p*p-3, ∀ x ∈ (terms k).take 1, p ∣ x

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
    (∃ k : ℕ, ∀ x ∈ (terms k).take r, p ∣ x) →
    ∃ j : ℕ, (∀ x ∈ (terms j).take r, p ∣ x) ∧ p ∣ next (terms j)

theorem occurs {k x : ℕ} (h : x ∈ terms k) : ∃ n : ℕ, a n = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  have hk : i < k+3 := by simpa only [List.length_reverse,(inv k).2.2.2.2] using hi
  refine ⟨i+1,?_⟩
  rw [a_eq (by omega) (by omega : i+1≤k+3)]
  obtain ⟨s,hs⟩ := rev_prefix k 3
  rw [hs,Nat.add_sub_cancel,List.getD_append _ _ _ _ hi,List.getD_eq_getElem _ _ hi]
  exact he

theorem candidate {m k : ℕ} (hm : 0 < m) (hne : ¬∃ n, a n=m)
    (h : ∀ y ∈ (terms k).take m.primeFactorsList.length, 1 < Nat.gcd m y) :
    next (terms k) ≤ m :=
  Nat.sInf_le ⟨hm,fun hx => hne (occurs hx),h⟩

lemma fresh_next (k : ℕ) : next (terms k) ∉ terms k :=
  (List.nodup_cons.mp (inv (k+1)).2.1).1

lemma distinct_next : Function.Injective (fun k => next (terms k)) := by
  have ha (k j : ℕ) (h : k<j) : next (terms k) ≠ next (terms j) := by
    intro he
    apply fresh_next j
    rw [← he]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j from h)
    obtain ⟨s,hs⟩ := rev_prefix (k+1) d
    apply List.mem_reverse.mp
    rw [hs]
    exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_cons_self))
  intro i j h
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (ha i j ht h).elim
  · exact ht
  · exact (ha j i ht h.symm).elim

lemma far (m : ℕ) : ∃ K : ℕ, ∀ k ≥ K, m < next (terms k) := by
  have hf : {k | next (terms k) ≤ m}.Finite :=
    (Set.finite_Iic m).preimage distinct_next.injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  exact ⟨b+1,fun k hk => by
    by_contra! h
    have := hb (show k ∈ {j | next (terms j) ≤ m} from h)
    omega⟩

theorem long_run (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ k, ∀ x ∈ (terms k).take (r+1), p ∣ x := by
  induction r with
  | zero =>
    obtain ⟨k,_,hk⟩ := h₁ p hp
    exact ⟨k,hk⟩
  | succ r ih =>
    obtain ⟨k,hk,hd⟩ := h₂ p hp _ (by omega) ih
    refine ⟨k+1,?_⟩
    rw [terms_succ,List.take_succ_cons]
    exact List.forall_mem_cons.mpr ⟨hd,hk⟩

theorem main : H1 → H2 → OMA.R_oeis_a356851_R1.H2 := by
  intro h₁ h₂ m hm
  by_contra hno
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨K,hK⟩ := far m
  obtain ⟨k,hk⟩ := long_run h₁ h₂ hp (K+m.primeFactorsList.length+3)
  have hlen : K+m.primeFactorsList.length+3+1 < (terms k).length := by
    by_contra! h
    rw [List.take_of_length_le h] at hk
    exact hp.not_dvd_one (hk 1 (inv k).2.2.2.1)
  rw [(inv k).2.2.2.2] at hlen
  apply (not_le_of_gt (hK k (by omega)))
  apply candidate (by omega) hno
  intro y hy
  have hsub : y ∈ (terms k).take (K+m.primeFactorsList.length+3+1) := by
    apply List.mem_of_mem_take (i:=m.primeFactorsList.length)
    rw [List.take_take,min_eq_left (by omega)]
    exact hy
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < m))
    (Nat.dvd_gcd (Nat.minFac_dvd m) (hk _ hsub)))

end OMA.R_oeis_a356851_R1_H2_R1
