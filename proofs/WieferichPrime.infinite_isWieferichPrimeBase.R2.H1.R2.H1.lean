import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R2
import Mathlib

/-! A prime appears at only one first stage. Test its multiplicity at that stage. -/

open OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2

namespace FactorialEntry

theorem entry {a p n : ℕ} (ha : 1 < a) (hp : p.Prime)
    (old : ¬ p ∣ a ^ n.factorial - 1) (new : p ∣ a ^ (n+1).factorial - 1) :
    n + 1 < p ∧ (p ^ 2 ∣ a ^ (n+1).factorial - 1 ↔ IsWieferichPrimeBase a p) := by
  let m := (n+1).factorial
  have pos := Nat.factorial_pos (n+1)
  have lower : 1 ≤ a ^ m := (Nat.one_lt_pow pos.ne' ha).le
  have unit := (Nat.modEq_iff_dvd' lower).2 new
  have cop : a.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    exact hp.not_dvd_one ((unit.dvd_iff (dvd_refl _)).2 (dvd_pow bad pos.ne'))
  have big : n+1 < p := by
    by_contra! h
    have pe := hp.two_le
    have dvd : p-1 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact old ((Nat.ModEq.pow_card_sub_one_eq_one hp cop).symm.dvd'.trans
      (Nat.pow_sub_one_dvd_pow_sub_one a dvd))
  refine ⟨big,?_⟩
  have nd : ¬ p ∣ m := fun e => big.not_ge (hp.dvd_factorial.mp e)
  have crit := power_base_criterion (k := m) hp (by omega : 0 < a) cop
  rw [or_iff_right nd] at crit
  rw [← crit,
    isWieferichPrimeBase_iff_pow_modEq (pow_ne_zero _ (by omega : a ≠ 0)),
    and_iff_right hp]
  change p^2 ∣ a^m - 1 ↔ (a^m)^(p-1) ≡ 1 [MOD p^2]
  constructor
  · intro h
    simpa using Nat.ModEq.pow (p-1) ((Nat.modEq_iff_dvd' lower).2 h).symm
  · intro h
    obtain ⟨q,hq⟩ := new
    have eq : a^m = 1+p*q := by change a^m - 1 = p*q at hq; omega
    rw [eq] at h
    have div := (principal_unit_eq_one hp).1 ((principal_unit_pow p q (p-1)).symm.trans h)
    have small : ¬ p ∣ p-1 := by
      have := hp.two_le
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have dq := (hp.dvd_mul.mp div).resolve_left small
    rw [hq, sq]
    exact Nat.mul_dvd_mul_left _ dq

/-- The two classical base-two examples enter together. Only small
residue powers are evaluated, even though the last exponent is 13!. -/
theorem joint_example (a : ℕ) (ha : a = 2) :
    Nat.Coprime (1093*3511) (a ^ (12 : ℕ).factorial - 1) ∧
    (1093*3511 : ℕ) ^ 2 ∣ a ^ (13 : ℕ).factorial - 1 := by
  suffices general : ∀ F : ℕ → ℕ, F 1 = 2 → (∀ i, F (i+1) = F i ^ (i+1)) →
      1 ≤ F 12 → Nat.Coprime (1093*3511) (F 12 - 1) ∧ (1093*3511)^2 ∣ F 13 - 1 by
    exact general (fun i => a ^ i.factorial) (by simp [ha])
      (fun i => by rw [Nat.factorial_succ, Nat.mul_comm, pow_mul])
      (Nat.one_le_pow _ _ (by omega))
  intro F base recur le
  let M : ℕ := (1093*3511)^2
  have step (i x y : ℕ) (h : F i ≡ x [MOD M])
      (e : x ^ (i+1) ≡ y [MOD M]) : F (i+1) ≡ y [MOD M] := by
    rw [recur]
    exact (h.pow _).trans e
  have h1 : F 1 ≡ 2 [MOD M] := by rw [base]
  have h2 := step 1 _ 4 h1 (by decide)
  have h3 := step 2 _ 64 h2 (by decide)
  have h4 := step 3 _ 16777216 h3 (by decide)
  have h5 := step 4 _ 3241028824396 h4 (by decide)
  have h6 := step 5 _ 14256381281613 h5 (by decide)
  have h7 := step 6 _ 5085549374404 h6 (by decide)
  have h8 := step 7 _ 4138038056675 h7 (by decide)
  have h9 := step 8 _ 7426007432379 h8 (by decide)
  have h10 := step 9 _ 3768463157779 h9 (by decide)
  have h11 := step 10 _ 195055104442 h10 (by decide)
  have h12 := step 11 _ 4633008786624 h11 (by decide)
  have h13 := step 12 _ 1 h12 (by decide)
  constructor
  · rw [Nat.coprime_mul_iff_left]
    constructor
    · apply (show Nat.Prime 1093 by norm_num).coprime_iff_not_dvd.mpr
      intro bad
      exact (by decide : ¬ (1 ≡ 4633008786624 [MOD 1093]))
        (((Nat.modEq_iff_dvd' le).2 bad).trans (h12.of_dvd (by decide)))
    · apply (show Nat.Prime 3511 by norm_num).coprime_iff_not_dvd.mpr
      intro bad
      exact (by decide : ¬ (1 ≡ 4633008786624 [MOD 3511]))
        (((Nat.modEq_iff_dvd' le).2 bad).trans (h12.of_dvd (by decide)))
  · exact h13.symm.dvd'

end FactorialEntry

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R2.H1 := by
  intro a ha
  constructor
  · intro inf N
    obtain ⟨p,hp,big⟩ := inf.exists_gt (a ^ N.factorial - 1)
    change IsWieferichPrimeBase a p at hp
    obtain ⟨prime,eq⟩ :=
      (isWieferichPrimeBase_iff_pow_modEq (by omega : a ≠ 0)).mp hp
    have avoid : ¬ p ∣ a ^ N.factorial - 1 :=
      Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt
        (Nat.one_lt_pow (Nat.factorial_pos _).ne' ha)) big
    have existsStage : ∃ j : ℕ, p ∣ a ^ j.factorial - 1 := by
      have := prime.two_le
      refine ⟨p-1,?_⟩
      have e : p ∣ a ^ (p-1) - 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans eq.symm.dvd'
      exact e.trans (Nat.pow_sub_one_dvd_pow_sub_one a
        (Nat.dvd_factorial (by omega) le_rfl))
    have later : N < Nat.find existsStage := by
      by_contra! h
      exact avoid ((Nat.find_spec existsStage).trans
        (Nat.pow_sub_one_dvd_pow_sub_one a (Nat.factorial_dvd_factorial h)))
    let n := Nat.find existsStage - 1
    have prev : ¬ p ∣ a ^ n.factorial - 1 := Nat.find_min existsStage (by dsimp [n]; omega)
    have hit : p ∣ a ^ (n+1).factorial - 1 := by
      rw [show n+1 = Nat.find existsStage by dsimp [n]; omega]
      exact Nat.find_spec existsStage
    exact ⟨n,by dsimp [n]; omega,p,prime.one_lt,prime.coprime_iff_not_dvd.mpr prev,
      (FactorialEntry.entry ha prime prev hit).2.mpr hp⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n,hn,d,hd,cop,dvd⟩ := h N
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hd.ne'
    have prev := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left pd cop)
    have sqdiv := (pow_dvd_pow_of_dvd pd 2).trans dvd
    have hit := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sqdiv
    obtain ⟨big,iff⟩ := FactorialEntry.entry ha hp prev hit
    exact ⟨p,iff.mp sqdiv,by omega⟩
