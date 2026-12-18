import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-! A cubic obstruction with no bound on a.
Use the Graham1052 path and tail bounds and the general
prime forcing and leaf partition (sources below). We charge a factor of three
to the odd-exponent seed, forbid edges into 7, and use prime gaps at 5 and 11.
This proves the cubic case used to eliminate the quartic case as well.
Related classification: Mason Hargrave, https://zenodo.org/records/24734755. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.lean#L228-L418 (via LTS Wiki)
namespace Cubic1052

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L307-L324 (via LTS Wiki)
private theorem mem_S_of_dvd_lhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 * 2 ^ a) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_right
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a)
  have hcopq : Nat.Coprime r (q ^ e) :=
    ((Nat.coprime_primes hr hq).mpr hrq).pow_right e
  have hcop : Nat.Coprime r (2 * (2 ^ a * q ^ e)) := by
    rw [show 2 * (2 ^ a * q ^ e) = (2 * 2 ^ a) * q ^ e by ring]
    exact hcop2.mul_right hcopq
  have hdS : r ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L326-L334 (via LTS Wiki)
private theorem no_sq_dvd_lhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) := by
  rw [hbal]
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.no_sq_dvd_rhs hq hr hr2 hrq
    (fun p hp => (hS p hp).1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L336-L343 (via LTS Wiki)
private theorem child_mem_S {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hd : r ∣ p + 1) : r ∈ S := by
  have hd' : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  exact mem_S_of_dvd_lhs hq hS hbal hr hr2 hrq (dvd_mul_of_dvd_right hd' _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L345-L364 (via LTS Wiki)
private theorem child_inj {a q e r p p' : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  have hr2 : r ^ 2 ∣ (1 + p) * (1 + p') := by
    rw [pow_two]
    exact mul_dvd_mul (by rwa [add_comm]) (by rwa [add_comm])
  exact dvd_mul_of_dvd_right (hr2.trans hprod) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L366-L378 (via LTS Wiki)
private theorem seed_disjoint_child {a q e r p : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hseed : r ∣ 1 + q ^ e)
    (hp : p ∈ S) : ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs hq hS hbal hr hr2 hrq
  have h1 : r ∣ (2 ^ a + 1) * (1 + q ^ e) := dvd_mul_of_dvd_right hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H1.R3.lean#L7-L34 (via LTS Wiki)
private theorem seeded_budget {a q e u : ℕ} {S : Finset ℕ}
    (hseed : q ∣ u) (hq : q.Prime) (hq2 : q ≠ 2) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : u * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) :
    (S.filter (fun p => q ∣ p + 1)).card + 1 ≤ e := by
  set Qq := S.filter (fun p => q ∣ p + 1)
  have hsub : Qq ⊆ S := Finset.filter_subset _ S
  have hqpow : q ^ Qq.card ∣ ∏ p ∈ Qq, (1 + p) := by
    have : ∏ _p ∈ Qq, q ∣ ∏ p ∈ Qq, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        rwa [add_comm]
    simpa using this
  have hqprod : q ^ Qq.card ∣ ∏ p ∈ S, (1 + p) :=
    hqpow.trans (Finset.prod_dvd_prod_of_subset Qq S (fun p => 1 + p) hsub)
  have hqrhs : q ^ (Qq.card + 1) ∣ (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e := by
    have hrhs : (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e = 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    rw [pow_succ']
    exact mul_dvd_mul hseed hqprod
  have hcop2 : Nat.Coprime q (2 * 2 ^ a) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a)
  have hcopS : Nat.Coprime q (∏ p ∈ S, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes hq (hS p hp).1).mpr (Ne.symm (hS p hp).2.2)
  have hcop : Nat.Coprime (q ^ (Qq.card + 1)) (2 * 2 ^ a * ∏ p ∈ S, p) :=
    (hcop2.mul_right hcopS).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop.dvd_of_dvd_mul_left hqrhs)

private theorem fifth {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hb : (2 ^ 5 + 1) * (1 + 3 ^ 3) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ 5 * 3 ^ 3) * ∏ p ∈ S, p) : False := by
  have h7 : 7 ∈ S := mem_S_of_dvd_lhs Nat.prime_three hS hb
    (by decide) (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _)
  have h11 : 11 ∈ S := mem_S_of_dvd_lhs Nat.prime_three hS hb
    (by decide) (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _)
  have sub : ({7,11} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h7
    · exact h11
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) sub
  rw [Finset.prod_pair (by decide)] at div
  have h : 2 ^ 7 ∣ 2 * (2 ^ 5 * 3 ^ 3) * ∏ p ∈ S, p := by
    rw [← hb]
    exact (show (2:ℕ)^7 ∣ (2 ^ 5 + 1) * (1 + 3 ^ 3) * ((1+7)*(1+11)) by decide).trans
      (mul_dvd_mul_left _ div)
  have cop : Nat.Coprime 2 (∏ p ∈ S, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (Ne.symm (hS p hp).2.1)
  exact (by decide : ¬ (2:ℕ)^7 ∣ 2 * (2 ^ 5 * 3 ^ 3))
    ((cop.pow_left 7).dvd_of_dvd_mul_right h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L444-L655 (via LTS Wiki)
set_option maxHeartbeats 1300000 in
theorem obstruction (a : ℕ) (S : Finset ℕ) (ha : 7 ≤ a) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 3) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * 3 ^ 3) * ∏ p ∈ S, p) : False := by
  have hq := Nat.prime_three
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha_odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨g, hg⟩ := exists_child
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else if p = 5 then 4 / 3 else
    if p = 7 ∨ p = 11 then 8 / 7 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ3 : β 3 = 1 := by norm_num [β]
  have hβ5 : β 5 = 4 / 3 := by norm_num [β]
  have hβ7 : β 7 = 8 / 7 := by norm_num [β]
  have hβ11 : β 11 = 8 / 7 := by norm_num [β]
  have hβ31 : β 31 = 16 / 15 := by norm_num [β]
  have hβ127 : β 127 = 64 / 63 := by norm_num [β]
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h5 : p = 5
    · subst p; norm_num [hβ5]
    by_cases h7 : p = 7
    · subst p; norm_num [hβ7]
    by_cases h11 : p = 11
    · subst p; norm_num [hβ11]
    simp only [β, (hS p hp).2.2, h5, h7, h11, false_or, if_false]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1 => by
    have := (hS _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  -- Apply path_bound to S
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' hgS heq => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      have hcq : g p ≠ 3 := (hS _ hgS).2.2
      exact child_inj hq hS hbal hp hp' hc.1 hc.2 hcq (hg p).1
        (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => by
      have hc := (hg p).2.2.1 (hg1 p hp hgS)
      have h3 := (hS _ hgS).2.2
      have h7 : g p ≠ 7 := by
        intro h
        exact seed_disjoint_child hq hS hbal (by decide : Nat.Prime 7)
          (by decide) (by decide) (by decide) hp (h ▸ (hg p).1)
      by_cases h5 : g p = 5
      · have d : 5 ∣ p + 1 := h5 ▸ (hg p).1
        have hmin : 19 ≤ p := by
          by_contra! h
          have test : ∀ x : Fin 19, x.val.Prime → ¬ 5 ∣ x.val + 1 := by decide
          exact test ⟨p,h⟩ (hS p hp).1 d
        rw [h5, hβ5]
        exact step_ge (by decide) hmin (hB p hp).2 (by norm_num)
      by_cases h11 : g p = 11
      · have d : 11 ∣ p + 1 := h11 ▸ (hg p).1
        have hmin : 43 ≤ p := by
          by_contra! h
          have test : ∀ x : Fin 43, x.val.Prime → ¬ 11 ∣ x.val + 1 := by decide
          exact test ⟨p,h⟩ (hS p hp).1 d
        rw [h11, hβ11]
        exact step_ge (by decide) hmin (hB p hp).2 (by norm_num)
      have hh : β (g p) = ((g p : ℚ) + 1) / ((g p : ℚ) - 1) := by
        simp [β,h3,h5,h7,h11]
      rw [hh]
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
        (B_step hc.1.two_le (two_mul_le hc.1 hc.2 (hS p hp).1 (hS p hp).2.1 (hg p).1)))
  -- Partition leaves L into Mersenne leaves (g r = 1) and q-leaves (g r = 3)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set LQ := L.filter (fun r => ¬ g r = 1)
  -- Split Mersenne leaves LM at 8191
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hβ3]
        · rw [hβ7]; norm_num
        · rw [hβ31]; norm_num
        · rw [hβ127]; norm_num)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact ⟨h1, by omega⟩
    have hle : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤
        ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).le)
        (fun r hr => (hB r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (hmemT r hr).1).2
        obtain ⟨k', hk'⟩ := (hg r').2.1 (Finset.mem_filter.mp (hmemT r' hr').1).2
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail ?_ ?_
    · exact Finset.prod_nonneg fun r hr =>
        (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le
    · rw [hβ3, hβ7, hβ31, hβ127]; norm_num
  -- Bound q-leaves LQ: every r ∈ LQ satisfies g r = 3, hence 3 ∣ r + 1 and 5 ≤ r
  have hLQ_sub : LQ ⊆ S.filter (fun p => 3 ∣ p + 1) := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc := (hg r).2.2.1 hgne1
    have hgq : g r = 3 := by
      by_contra hne
      exact hgnS (child_mem_S hq hS hbal hrS hc.1 hc.2 hne (hg r).1)
    exact Finset.mem_filter.mpr ⟨hrS, hgq ▸ (hg r).1⟩

  have hLQ_card : LQ.card ≤ 2 := by
    have seed := seeded_budget (dvd_mul_of_dvd_left h3seed _) hq (by decide) hS hbal
    exact (Finset.card_le_card hLQ_sub).trans (by omega)
  have tail : ∀ (T : Finset ℕ), T ⊆ LQ → 5 ∉ T →
      ∏ r ∈ T, β r ≤ (8/7 : ℚ) ^ T.card := by
    intro T ht hn
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun r hr =>
      (hβpos r (hLP r (Finset.mem_filter.mp (ht hr)).1)).le) ?_
    intro r hr
    have h5 : r ≠ 5 := by rintro rfl; contradiction
    have hrS := hLP r (Finset.mem_filter.mp (ht hr)).1
    have hd := (Finset.mem_filter.mp (hLQ_sub (ht hr))).2
    by_cases h11 : r = 11
    · rw [h11,hβ11]
    have big : 17 ≤ r := by
      by_contra! h
      have test : ∀ x : Fin 17, x.val.Prime → x.val ≠ 2 → x.val ≠ 5 →
          x.val ≠ 11 → ¬ 3 ∣ x.val + 1 := by decide
      exact test ⟨r,h⟩ (hS r hrS).1 (hS r hrS).2.1 h5 h11 hd
    exact (hB r hrS).2.trans ((B_anti (by decide) big).trans (by norm_num))
  have hLQ_prod : ∏ r ∈ LQ, β r ≤ 4 / 3 * (8 / 7) := by
    by_cases h5 : 5 ∈ LQ
    · rw [← Finset.mul_prod_erase LQ β h5, hβ5]
      have h := tail (LQ.erase 5) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
      have hc : (LQ.erase 5).card ≤ 1 := by rw [Finset.card_erase_of_mem h5]; omega
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) hc
    exact (tail LQ (Finset.Subset.refl _) h5).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8/7) hLQ_card).trans (by norm_num))
  -- Combine leaf products
  have hL_prod : ∏ r ∈ L, β r ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (4 / 3 * (8 / 7)) := by
    rw [← hsplit1]
    refine mul_le_mul hLM_prod hLQ_prod ?_ ?_
    · exact Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le
    · rw [hβ3, hβ7, hβ31, hβ127]; norm_num
  -- Rewrite the balance equation over ℚ
  have hEqQ : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (3 : ℚ) ^ 3) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ a + 1) * (1 + (3 : ℚ) ^ 3) * ∏ p ∈ S, (1 + (p : ℚ)) =
        2 * ((2 : ℚ) ^ a * (3 : ℚ) ^ 3) * ∏ p ∈ S, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hbal
      push_cast at h
      norm_num
      exact h
    have eprod : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
        (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
      ring
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hqepos : (0 : ℚ) < (3 : ℚ) ^ 3 := by positivity
    rw [eprod]
    field_simp
    linarith
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 129 / 128 := by
    have h2 : (2 : ℚ) ^ 7 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 7 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hTq : 1 + 1 / (3 : ℚ) ^ 3 ≤ 28 / 27 := by norm_num
  have hTmul : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (3 : ℚ) ^ 3) ≤ (129 / 128) * (28 / 27) :=
    mul_le_mul hT2 hTq (by positivity) (by norm_num)
  have h2le : (2 : ℚ) ≤ (129 / 128) * (28 / 27) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) * (4 / 3 * (8 / 7))) := by
    rw [← hEqQ]
    exact mul_le_mul hTmul (hpath.trans hL_prod)
      (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  rw [hβ3, hβ7, hβ31, hβ127] at h2le
  norm_num at h2le

end Cubic1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro a S ha ho hS hb
  by_cases big : 7 ≤ a
  · exact Cubic1052.obstruction a S big ho hS hb
  obtain ⟨k,hk⟩ := ho
  obtain rfl : a = 5 := by omega
  exact Cubic1052.fifth hS hb
