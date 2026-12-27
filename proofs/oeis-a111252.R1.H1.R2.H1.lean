import OMAReductions.R_oeis_a111252_R1_H1_R2
import Mathlib

/-! No two different integers strictly between consecutive squares
can both be d-th powers for any d ≥ 2. Thus assign each proper prime
power an odd prime dividing its exponent. The assignment is injective. -/

open Finset Chebyshev ArithmeticFunction
namespace SquareMass

private lemma spacing {a b d k : ℕ} (hd : 2 ≤ d) (lo : k^2 < a^d)
    (hi : b^d ≤ k^2+2*k) : b ≤ a := by
  by_contra! h
  obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2, by omega⟩
  have ap : 0 < a := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at lo
  have kp : k ≤ a^(j+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact lo.le.trans (Nat.pow_le_pow_right ap (by omega))
  apply hi.not_gt
  calc
    k^2+2*k < a^(j+2)+2*a^(j+1)+a^j := by omega
    _ = a^j*(a+1)^2 := by rw [pow_add,pow_add]; ring
    _ ≤ b^j*b^2 := Nat.mul_le_mul (Nat.pow_le_pow_left h.le _) (Nat.pow_le_pow_left h _)
    _ = b^(j+2) := (pow_add _ _ _).symm

private lemma charge {k n : ℕ} (lo : k^2 < n) (hi : n ≤ k^2+2*k)
    (np : ¬ n.Prime) (nz : vonMangoldt n ≠ 0) :
    ∃ d : ℕ, d.Prime ∧ 3 ≤ d ∧ d ≤ Nat.log 2 (k^2+2*k) ∧
      (∃ b : ℕ, b^d = n) ∧ vonMangoldt n ≤ Real.log ((k^2+2*k : ℕ) : ℝ) / d := by
  obtain ⟨p,e,pr,ep,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp nz)
  have ne : e ≠ 1 := by rintro rfl; simp [pr] at np
  obtain ⟨d,hd,dv⟩ := Nat.exists_prime_and_dvd ne
  have de := Nat.le_of_dvd ep dv
  have up : p^d ≤ k^2+2*k := (Nat.pow_le_pow_right pr.pos de).trans hi
  have dl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left pr.two_le d).trans up)
  obtain ⟨t,ht⟩ := dv
  have eq : (p^t)^d = p^e := by rw [← pow_mul, Nat.mul_comm, ← ht]
  have three : 3 ≤ d := by
    by_contra! small
    have dt : d = 2 := by have := hd.two_le; omega
    rw [dt] at eq
    have b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lo.trans_eq eq.symm)
    have ub := (Nat.pow_le_pow_left b 2).trans (eq.trans_le hi)
    nlinarith
  refine ⟨d,hd,three,dl,⟨_,eq⟩,?_⟩
  rw [vonMangoldt_apply_pow ep.ne', vonMangoldt_apply_prime pr,
      le_div_iff₀ (by positivity), mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by have := pr.pos; positivity) (by exact_mod_cast up)

end SquareMass

open SquareMass

theorem OMA.solution : OMA.R_oeis_a111252_R1_H1_R2.H1 := by
  intro k hk U
  let W := fun x : ℕ => (Ioc 0 x).filter (fun n => ¬ n.Prime)
  let S := W U \ W (k^2)
  let A := S.filter (fun n => vonMangoldt n ≠ 0)
  let D := (Icc 3 (Nat.log 2 U)).filter Nat.Prime
  let weight := fun d : ℕ => Real.log U / d
  have sub : W (k^2) ⊆ W U := by
    intro n hn
    simp only [W,mem_filter,mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans (Nat.le_add_right _ _)⟩,hn.2⟩
  have member {n : ℕ} (h : n ∈ A) :
      k^2 < n ∧ n ≤ U ∧ ¬ n.Prime ∧ vonMangoldt n ≠ 0 := by
    simp only [A,S,W,mem_filter,mem_sdiff,mem_Ioc] at h
    exact ⟨lt_of_not_ge (fun le => h.1.2 ⟨⟨h.1.1.1.1,le⟩,h.1.1.2⟩),
      h.1.1.1.2,h.1.1.2,h.2⟩
  have can (n : ℕ) (hn : n ∈ A) :
      ∃ d ∈ D, (∃ b : ℕ, b^d = n) ∧ vonMangoldt n ≤ weight d := by
    obtain ⟨l,u,np,nz⟩ := member hn
    obtain ⟨d,pr,lo,hi,pow,le⟩ := charge l u np nz
    exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,pr⟩,pow,le⟩
  choose! f hf using can
  have inj : Set.InjOn f A := by
    intro a ha b hb eq
    obtain ⟨mem,⟨s,hs⟩,_⟩ := hf a ha
    obtain ⟨_,⟨t,ht⟩,_⟩ := hf b hb
    rw [← eq] at ht
    have big := (mem_filter.mp mem).2.two_le
    have sta := member ha
    have stb := member hb
    have e : s = t := le_antisymm
      (spacing big (stb.1.trans_eq ht.symm) (hs.trans_le sta.2.1))
      (spacing big (sta.1.trans_eq hs.symm) (ht.trans_le stb.2.1))
    rw [← hs,← ht,e]
  have logpos : 0 ≤ Real.log U :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by unfold U; nlinarith))
  have mass : (∑ n ∈ S, vonMangoldt n) ≤ ∑ d ∈ D, weight d := by
    calc
      _ = ∑ n ∈ A, vonMangoldt n := by
        symm
        exact sum_subset (filter_subset _ _) fun n hn h =>
          by_contra fun ne => h (mem_filter.mpr ⟨hn,ne⟩)
      _ ≤ ∑ n ∈ A, weight (f n) := sum_le_sum fun i hi => (hf i hi).2.2
      _ = ∑ d ∈ A.image f, weight d := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
          exact (hf n hn).1
        · intro d _ _
          exact div_nonneg logpos (by positivity)
  have toSum (x : ℕ) : psi x - theta x = ∑ n ∈ W x, vonMangoldt n := by
    simpa only [Nat.floor_natCast,W] using psi_sub_theta_eq_sum_not_prime (x:ℝ)
  have diff : (psi U-theta U) - (psi (↑(k^2) : ℝ)-theta (↑(k^2) : ℝ)) ≤
      ∑ d ∈ D, weight d := by
    rw [toSum,toSum,← sum_sdiff sub,add_sub_cancel_right]
    exact mass
  change psi U - psi (↑(k^2) : ℝ) ≤ theta U - theta (↑(k^2) : ℝ) +
    ∑ d ∈ D, weight d
  linarith only [diff]
