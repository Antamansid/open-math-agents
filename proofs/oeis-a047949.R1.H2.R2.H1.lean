import OMAReductions.R_oeis_a047949_R1_H2_R2

/-! A composite with odd factor count has at least three prime factors
with multiplicity. -/
namespace OddLength
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54eb610447ba85eccad1c2750b916d9bff561c3f/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

theorem check (y : ℕ) (hy : 1 < y) (ho : Odd y.primeFactorsList.length)
    (hc : ¬ y.Prime) : y.minFac^3 ≤ y := by
  have nz : y ≠ 0 := by omega
  have hlen : y.primeFactorsList.length ≠ 1 := by
    intro h
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
    have hh := Nat.prod_primeFactorsList nz
    rw [hp,List.prod_singleton] at hh
    exact hc (Nat.prime_of_mem_primeFactorsList (n := y) (by rw [hp,hh];simp))
  have hl : 3 ≤ y.primeFactorsList.length := by
    obtain ⟨k,hk⟩ := ho
    omega
  exact le_trans (Nat.pow_le_pow_right (Nat.minFac_pos y) hl)
    (minFac_pow_length y nz)
end OddLength

theorem OMA.solution : OMA.R_oeis_a047949_R1_H2_R2.H1 := OddLength.check
