import OMAReductions.R_oeis_a242241_R1

/-!
For a prime p = 2n+1 the full inverse-square sum modulo p vanishes.
Reflection makes the two halves equal, so p divides the reduced numerator at n.
An earlier zero within seven steps is detected by a fixed odd reciprocal-square
sum. Factoring its numerator leaves eight possible indices, six of which have
an explicit alternative prime. The residuals concern the other two indices and the
midpoints whose earlier zeros are all more than seven steps away.
-/

open Finset
open scoped BigOperators

namespace A242241Transfer

open OMA.S_oeis_a242241

theorem rat_sum_cast {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ((f i).den : ZMod p) ≠ 0) :
    ((∑ i ∈ s, f i).den : ZMod p) ≠ 0 ∧
      (((∑ i ∈ s, f i) : ℚ) : ZMod p) = ∑ i ∈ s, (f i : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hda := h a (mem_insert_self _ _)
    have ⟨hds, hcast⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    simp only [sum_insert ha]
    constructor
    · obtain ⟨q,hq⟩ := Rat.add_den_dvd (f a) (∑ i ∈ s, f i)
      intro hzero
      have hh := congrArg (fun x : ℕ => (x : ZMod p)) hq
      push_cast at hh
      rw [hzero, zero_mul] at hh
      exact mul_ne_zero hda hds hh
    · rw [Rat.cast_add_of_ne_zero hda hds, hcast]

theorem recip_sq_den_ne {p i : ℕ} [Fact p.Prime] (hi : 0 < i) (hp : i < p) :
    ((1 / (i : ℚ)^2 : ℚ).den : ZMod p) ≠ 0 := by
  rw [← Nat.cast_pow, one_div, Rat.inv_natCast_den]
  simp only [pow_ne_zero _ hi.ne', if_false, Nat.cast_pow]
  exact pow_ne_zero _ (fun h => (Nat.not_dvd_of_pos_of_lt hi hp) ((ZMod.natCast_eq_zero_iff i p).mp h))

@[simp] theorem cast_recip_sq {p i : ℕ} [Fact p.Prime] :
    ((1 / (i : ℚ)^2 : ℚ) : ZMod p) = 1 / (i : ZMod p)^2 := by
  rw [← Nat.cast_pow, one_div, Rat.cast_inv_nat]
  simp [one_div]

theorem rat_zero_of_den_ne {p : ℕ} [Fact p.Prime] (q : ℚ)
    (hd : (q.den : ZMod p) ≠ 0) : RatModZero q p ↔ (q : ZMod p) = 0 := by
  unfold RatModZero
  rw [Rat.cast_def, div_eq_zero_iff]
  rw [or_iff_left hd, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem numerator_iff {p n : ℕ} [Fact p.Prime] (h : n < p) :
    RatModZero (H2 n) p ↔ (∑ i ∈ Icc 1 n, 1 / (i : ZMod p)^2) = 0 := by
  have hh := rat_sum_cast p (Icc 1 n) (fun i : ℕ => 1 / (i : ℚ)^2) (fun i hi =>
    recip_sq_den_ne (by have := (mem_Icc.mp hi).1; omega) ((mem_Icc.mp hi).2.trans_lt h))
  unfold H2
  rw [rat_zero_of_den_ne _ hh.1, hh.2]
  simp only [cast_recip_sq]

private theorem full_field_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (∑ i ∈ Icc 1 (p-1), 1 / (i : ZMod p)^2) = 0 := by
  let _ : NeZero p := ⟨by omega⟩
  let e : ZMod p ≃ ZMod p :=
    ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  have hz : (∑ x : ZMod p, 1 / x^2) = 0 := by
    calc
      _ = ∑ x : ZMod p, x^2 :=
        Fintype.sum_equiv e _ _ (fun x => by
          change 1 / x^2 = (x⁻¹)^2
          simp [one_div, inv_pow])
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by
        rw [ZMod.card]
        omega)
  have he : (∑ i : Fin p, 1 / (i.val : ZMod p)^2) = ∑ x : ZMod p, 1 / x^2 := by
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (fun i => ?_)
    have hc : (ZMod.finEquiv p).toEquiv i = (i.val : ZMod p) := by
      apply ZMod.val_injective p
      rw [ZMod.val_natCast_of_lt i.isLt]
      cases p with
      | zero => omega
      | succ p => rfl
    rw [hc]
  have hNat : (∑ i ∈ range p, 1 / (i : ZMod p)^2) =
      ∑ i : Fin p, 1 / (i.val : ZMod p)^2 := by
    refine sum_bij (fun i hi => (⟨i, mem_range.mp hi⟩ : Fin p)) ?_ ?_ ?_ ?_
    · simp
    · intro i _ j _ h
      exact congrArg Fin.val h
    · intro i _
      exact ⟨i.val, mem_range.mpr i.isLt, rfl⟩
    · intro i hi
      rfl
  have he := hNat.trans he
  have hr : range p = insert 0 (Icc 1 (p-1)) := by
    ext x
    simp only [mem_range, mem_Icc, mem_insert]
    omega
  rw [hr, sum_insert (by simp)] at he
  simp only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, zero_add] at he
  exact he.trans hz

theorem midpoint_field_zero {p n : ℕ} [Fact p.Prime] (hp : 3 < p) (hpn : p = 2*n+1) :
    (∑ i ∈ Icc 1 n, 1 / (i : ZMod p)^2) = 0 := by
  have hfull := full_field_zero p hp
  rw [show p-1 = 2*n by omega] at hfull
  have hset : Icc 1 (2*n) = Icc 1 n ∪ Icc (n+1) (2*n) := by
    ext i
    simp only [mem_Icc, mem_union]
    omega
  have hdis : Disjoint (Icc 1 n) (Icc (n+1) (2*n)) := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [mem_Icc] at hi hj
    omega
  have hmirror : (∑ i ∈ Icc 1 n, 1 / (i : ZMod p)^2) =
      ∑ i ∈ Icc (n+1) (2*n), 1 / (i : ZMod p)^2 := by
    refine sum_bij' (fun i _ => p-i) (fun i _ => p-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      omega
    · intro i hi
      have hile : i ≤ p := by have := (mem_Icc.mp hi).2; omega
      simp [Nat.cast_sub hile]
  rw [hset, sum_union hdis, ← hmirror] at hfull
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ))
      (show 2 < p by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  rw [← two_mul] at hfull
  exact (mul_eq_zero.mp hfull).resolve_left htwo

theorem midpoint_numerator_zero {p n : ℕ} [Fact p.Prime] (hp : 3 < p) (hpn : p = 2*n+1) :
    RatModZero (H2 n) p :=
  (numerator_iff (by omega)).2 (midpoint_field_zero hp hpn)

theorem primitive_large {p n : ℕ} [Fact p.Prime] (hp : 3 < p)
    (earlier : ∀ k, 0 < k → k < n → ¬ RatModZero (H2 k) p) : 2*n+1 ≤ p := by
  have hOdd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hh : p = 2*(p/2)+1 := by omega
  by_contra! h
  exact earlier (p/2) (by omega) (by omega) (midpoint_numerator_zero hp hh)

private theorem midpoint_split {p n s : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hpn : p = 2*n+1) (hs : s ≤ n) :
    (∑ i ∈ Icc 1 n, 1 / (i : ZMod p)^2) =
      (∑ i ∈ Icc 1 (n-s), 1 / (i : ZMod p)^2) + 4*(∑ j ∈ range s, 1 / ((2*j+1 : ℕ) : ZMod p)^2) := by
  have hset : Icc 1 n = Icc 1 (n-s) ∪ Ioc (n-s) n := by
    ext x
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hdis : Disjoint (Icc 1 (n-s)) (Ioc (n-s) n) := by
    refine disjoint_left.2 ?_
    intro x h hx
    simp only [mem_Icc, mem_Ioc] at h hx
    omega
  rw [hset, sum_union hdis, mul_sum]
  congr 1
  refine sum_bij' (fun i _ => n-i) (fun j _ => n-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Ioc, mem_range] at hi ⊢
    omega
  · intro j hj
    simp only [mem_Ioc, mem_range] at hj ⊢
    omega
  · intro i hi
    simp only [mem_Ioc] at hi
    omega
  · intro j hj
    simp only [mem_range] at hj
    omega
  · intro i hi
    have him := mem_Ioc.mp hi
    have hNat : 2*i+(2*(n-i)+1)=p := by omega
    have hfield := congrArg (fun x : ℕ => (x : ZMod p)) hNat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at hfield
    have hneg : (2 : ZMod p) * i = -((2*(n-i)+1 : ℕ) : ZMod p) := by
      push_cast
      linear_combination hfield
    have hi0 : (i : ZMod p) ≠ 0 := by
      exact fun h => Nat.not_dvd_of_pos_of_lt (by omega : 0 < i)
        (by omega : i < p) ((ZMod.natCast_eq_zero_iff i p).mp h)
    have h2 : (2 : ZMod p) ≠ 0 := by
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ))
        (by omega : 2 < p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    calc
      _ = 4 * (1 / ((2 : ZMod p)*i)^2) := by
        field_simp [hi0,h2]
        ring
      _ = _ := by rw [hneg, neg_sq]

theorem odd_tail_iff {p n s : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hpn : p = 2*n+1) (hs : s ≤ n) :
    RatModZero (H2 (n-s)) p ↔ RatModZero ((∑ j ∈ range s, 1 / ((2*j+1 : ℕ) : ℚ)^2)) p := by
  have h := midpoint_split hp hpn hs
  rw [midpoint_field_zero hp hpn] at h
  have hcast := rat_sum_cast p (range s) (fun j : ℕ => 1 / ((2*j+1 : ℕ) : ℚ)^2) (fun j hj =>
    recip_sq_den_ne (by omega) (by have := mem_range.mp hj; omega))
  rw [numerator_iff (by omega : n-s < p), rat_zero_of_den_ne _ hcast.1, hcast.2]
  simp only [cast_recip_sq]
  have h4 : (4 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < (4 : ℕ))
      (show 4 < p by omega) ((ZMod.natCast_eq_zero_iff 4 p).mp h)
  constructor
  · intro ha
    rw [ha, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h4
  · intro ha
    rwa [ha, mul_zero, add_zero, eq_comm] at h

private theorem tail_num_dvd {p s : ℕ} (h : RatModZero ((∑ j ∈ range s, 1 / ((2*j+1 : ℕ) : ℚ)^2)) p) :
    p ∣ ((∑ j ∈ range s, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs := by
  obtain ⟨u,hu⟩ := h
  rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_right p u.natAbs

set_option maxHeartbeats 1500000 in
theorem near_zero_exception {p s : ℕ} (hp : p.Prime) (hp27 : 27 < p)
    (hs : 0 < s) (h7 : s ≤ 7) (hz : RatModZero ((∑ j ∈ range s, 1 / ((2*j+1 : ℕ) : ℚ)^2)) p) :
    p = 37 ∨ p = 59 ∨ p = 181 ∨ p = 211 ∨ p = 2609 ∨ p = 3229 ∨ p = 17911 ∨ p = 135721 := by
  have hd := tail_num_dvd hz
  interval_cases s
  · have hn : ((∑ j ∈ range 1, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 1 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (1 : ℕ).primeFactors = ∅ := by decide +kernel
    rw [hf] at hpF
    simp at hpF
  · have hn : ((∑ j ∈ range 2, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 10 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (10 : ℕ).primeFactors = {2, 5} := by decide +kernel
    rw [hf] at hpF
    simp at hpF
    omega
  · have hn : ((∑ j ∈ range 3, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 259 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (259 : ℕ).primeFactors = {7, 37} := by decide +kernel
    rw [hf] at hpF
    simp at hpF
    omega
  · have hn : ((∑ j ∈ range 4, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 12916 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (12916 : ℕ).primeFactors = {2, 3229} := by decide +kernel
    rw [hf] at hpF
    simp at hpF
    omega
  · have hn : ((∑ j ∈ range 5, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 117469 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (117469 : ℕ).primeFactors = {11, 59, 181} := by decide +kernel
    rw [hf] at hpF
    simp at hpF
    omega
  · have hn : ((∑ j ∈ range 6, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 14312974 := by decide +kernel
    rw [hn] at hd
    have hpF := (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩)
    have hf : (14312974 : ℕ).primeFactors = {2, 13, 211, 2609} := by decide +kernel
    rw [hf] at hpF
    simp at hpF
    omega
  · have hn : ((∑ j ∈ range 7, 1 / ((2*j+1 : ℕ) : ℚ)^2)).num.natAbs = 2430898831 := by decide +kernel
    rw [hn, show (2430898831 : ℕ) = 17911 * 135721 by decide] at hd
    rcases hp.dvd_mul.mp hd with hl | hr
    · have hq : Nat.Prime 17911 := by norm_num
      rcases (Nat.dvd_prime hq).mp hl with h | h <;> omega
    · have hq : Nat.Prime 135721 := by norm_num
      rcases (Nat.dvd_prime hq).mp hr with h | h <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem fold_witnesses {n : ℕ}
    (h : n = 18 ∨ n = 29 ∨ n = 90 ∨ n = 105 ∨ n = 1304 ∨ n = 1614) :
    ∃ p : ℕ, p.Prime ∧ 2*n+1 < p ∧ RatModZero (H2 n) p ∧
      ∀ k, 0 < k → k < n → ¬ RatModZero (H2 k) p := by
  let step (p : ℕ) (s : ZMod p × Bool) (k : ℕ) : ZMod p × Bool :=
    (s.1 + (((k+1 : ℕ) : ZMod p)^2)⁻¹, s.2 && decide (0 < k → s.1 ≠ 0))
  let state (p m : ℕ) := (List.range m).foldl (step p) (0,true)
  have exact_state {p : ℕ} [Fact p.Prime] (m : ℕ) :
      (state p m).1 = (∑ i ∈ Icc 1 m, 1 / (i : ZMod p)^2) ∧
        ((state p m).2 = true ↔
          ∀ j, 0 < j → j < m → (∑ i ∈ Icc 1 j, 1 / (i : ZMod p)^2) ≠ 0) := by
    induction m with
    | zero =>
      exact ⟨by simp [state], by simp [state]⟩
    | succ k ih =>
      have hs : state p (k+1) = step p (state p k) k := by
        simp [state,List.range_succ]
      have hf : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      rw [hs]
      change (state p k).1 + (((k+1 : ℕ) : ZMod p)^2)⁻¹ = _ ∧
        (((state p k).2 && decide (0 < k → (state p k).1 ≠ 0)) = true ↔ _)
      rw [ih.1]
      refine ⟨by rw [hf, sum_insert (by simp), add_comm, one_div], ?_⟩
      rw [Bool.and_eq_true, ih.2, decide_eq_true_eq]
      constructor
      · rintro ⟨hlo, heq⟩ j hj hjk
        by_cases h : j = k
        · subst j
          exact heq hj
        · exact hlo j hj (by omega)
      · intro hall
        exact ⟨fun j hj hjk => hall j hj (by omega), fun hk => hall k hk (by omega)⟩
  have yield_witness {p m : ℕ} [Fact p.Prime] (hp : m < p)
      (h : (state p m).1 = 0 ∧ (state p m).2 = true) :
      RatModZero (H2 m) p ∧ ∀ k, 0 < k → k < m → ¬ RatModZero (H2 k) p := by
    have H := exact_state (p := p) m
    exact ⟨(numerator_iff hp).2 (H.1.symm.trans h.1),
      fun k hk hkm hz => H.2.mp h.2 k hk hkm ((numerator_iff (hkm.trans hp)).1 hz)⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : (state 8821 18).1 = 0 ∧ (state 8821 18).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 8821 := by norm_num
    let _ : Fact (Nat.Prime 8821) := ⟨hp⟩
    exact ⟨8821, hp, by decide, yield_witness (by decide : 18 < 8821) hc⟩
  · have hc : (state 6823 29).1 = 0 ∧ (state 6823 29).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 6823 := by norm_num
    let _ : Fact (Nat.Prime 6823) := ⟨hp⟩
    exact ⟨6823, hp, by decide, yield_witness (by decide : 29 < 6823) hc⟩
  · have hc : (state 5647 90).1 = 0 ∧ (state 5647 90).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 5647 := by norm_num
    let _ : Fact (Nat.Prime 5647) := ⟨hp⟩
    exact ⟨5647, hp, by decide, yield_witness (by decide : 90 < 5647) hc⟩
  · have hc : (state 1453 105).1 = 0 ∧ (state 1453 105).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 1453 := by norm_num
    let _ : Fact (Nat.Prime 1453) := ⟨hp⟩
    exact ⟨1453, hp, by decide, yield_witness (by decide : 105 < 1453) hc⟩
  · have hc : (state 128291 1304).1 = 0 ∧ (state 128291 1304).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 128291 := by norm_num
    let _ : Fact (Nat.Prime 128291) := ⟨hp⟩
    exact ⟨128291, hp, by decide, yield_witness (by decide : 1304 < 128291) hc⟩
  · have hc : (state 2537159 1614).1 = 0 ∧ (state 2537159 1614).2 = true := by
      simp only [state,step]
      decide +kernel
    have hp : Nat.Prime 2537159 := by norm_num
    let _ : Fact (Nat.Prime 2537159) := ⟨hp⟩
    exact ⟨2537159, hp, by decide, yield_witness (by decide : 1614 < 2537159) hc⟩

end A242241Transfer

namespace OMA.R_oeis_a242241_R1_H1_R1

open A242241Transfer OMA.S_oeis_a242241

/-- The two remaining indices at which a zero can occur within seven steps. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 8955 ∨ n = 67860 →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 < p ∧ RatModZero (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ)^2) p ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ)^2) p

/-- The prime midpoint has an earlier zero and every earlier zero is over seven steps away. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → (2*n+1).Prime → n ≠ 8955 → n ≠ 67860 →
    (∃ k : ℕ, 0 < k ∧ k < n ∧ RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ)^2) (2*n+1)) →
    (∀ k : ℕ, 0 < k → k < n → n ≤ k+7 → ¬ RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ)^2) (2*n+1)) →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 < p ∧ RatModZero (∑ i ∈ Finset.Icc 1 n, 1 / (i : ℚ)^2) p ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ RatModZero (∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ)^2) p

theorem main : H1 → H2 → OMA.R_oeis_a242241_R1.H1 := by
  intro hOne hFar n hn hp
  change ∃ p : ℕ, p.Prime ∧ RatModZero (OMA.S_oeis_a242241.H2 n) p ∧
    ∀ k : ℕ, 0 < k → k < n → ¬ RatModZero (OMA.S_oeis_a242241.H2 k) p
  have hp27 : 27 < 2*n+1 := by
    by_contra! h
    have hn13 : n = 13 := by omega
    subst n
    exact (by decide : ¬ Nat.Prime 27) hp
  by_cases hn' : n = 8955 ∨ n = 67860
  · obtain ⟨p,hp,_,hz,he⟩ := hOne n hn'
    exact ⟨p,hp,hz,he⟩
  let _ : Fact ((2*n+1).Prime) := ⟨hp⟩
  have hmid := midpoint_numerator_zero (p := 2*n+1) (by omega : 3 < 2*n+1) rfl
  by_cases hgood : ∀ k : ℕ, 0 < k → k < n → ¬ RatModZero (OMA.S_oeis_a242241.H2 k) (2*n+1)
  · exact ⟨2*n+1,hp,hmid,hgood⟩
  · push Not at hgood
    by_cases hshort : ∀ k : ℕ, 0 < k → k < n → n ≤ k+7 →
        ¬ RatModZero (OMA.S_oeis_a242241.H2 k) (2*n+1)
    · obtain ⟨p,hp,_,hz,he⟩ := hFar n hn hp (fun h => hn' (Or.inl h)) (fun h => hn' (Or.inr h)) hgood hshort
      exact ⟨p,hp,hz,he⟩
    · push Not at hshort
      obtain ⟨k,hk,hkn,hnear,hz⟩ := hshort
      have H := (odd_tail_iff (p := 2*n+1) (n := n) (s := n-k)
        (by omega) rfl (by omega)).1 (by rwa [show n-(n-k) = k by omega])
      have hex := near_zero_exception hp hp27 (by omega : 0 < n-k)
        (by omega) H
      obtain ⟨p,hp,_,hz,he⟩ := fold_witnesses (n := n) (by omega)
      exact ⟨p,hp,hz,he⟩

end OMA.R_oeis_a242241_R1_H1_R1
