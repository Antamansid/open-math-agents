import OMAReductions.R_oeis_a178916_R1

/-! Explicit integral widths up to row 44. Beyond that point it suffices to
avoid divisors strictly above n up to the square root, at offsets 1 or prime.
The offset condition excludes smaller divisors by factorial divisibility. -/
namespace OMA.R_oeis_a178916_R1_H2_R1

private theorem logbound (n : ℕ) (hn : 15 < n) :
    ((if n < 27 then 23 else if n < 32 then 30 else 36 : ℕ):ℝ) ≤
      3 * Real.log n ^ 2 := by
  have lg (i j : ℕ) (h : 2^i ≤ n^j) :
      (i:ℝ)*Real.log 2 ≤ j*Real.log n := by
    rw [← Real.log_pow,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  split
  · have a := lg 4 1 (by norm_num;omega)
    norm_num at a ⊢
    nlinarith [Real.log_two_gt_d9]
  split
  · have u : 27 ≤ n := by omega
    have a := lg 14 3 ((by decide : 2^14 ≤ 27^3).trans (Nat.pow_le_pow_left u _))
    norm_num at a ⊢
    nlinarith [Real.log_two_gt_d9]
  · have a := lg 5 1 (by norm_num;omega)
    norm_num at a ⊢
    nlinarith [Real.log_two_gt_d9]

def H1 : Prop := ∀ n : ℕ, 15 < n → n ≤ 44 → ∀ k : ℕ, 1 ≤ k → k ≤ n →
  ∃ p : ℕ, Nat.Prime p ∧ k*n.factorial+1 ≤ p ∧
    p ≤ k*n.factorial + (if n < 27 then 23 else if n < 32 then 30 else 36)*n

def H2 : Prop := ∀ n : ℕ, 44 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
  ∃ r : ℕ, (r=1 ∨ (n < r ∧ r.Prime)) ∧ (r:ℝ) ≤ 3*n*Real.log n ^ 2 ∧
    ∀ q : ℕ, q.Prime → n < q → q^2 ≤ k*n.factorial+r → ¬ q ∣ k*n.factorial+r

theorem main : H1 → H2 → OMA.R_oeis_a178916_R1.H2 := by
  intro h1 h2 n hn k hk kn
  rcases le_or_gt n 44 with le|gt
  · obtain ⟨p,prime,l,r⟩ := h1 n hn le k hk kn
    refine ⟨p,prime,l,?_⟩
    have b := mul_le_mul_of_nonneg_right (logbound n hn) (Nat.cast_nonneg (α:=ℝ) n)
    have c := Nat.cast_le (α:=ℝ) |>.mpr r
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at c
    linarith
  obtain ⟨r,hr,l,h⟩ := h2 n gt k hk kn
  have pos : 1 ≤ r := by rcases hr with a|a <;> omega
  have p : 1 < k*n.factorial+r := by have := Nat.mul_pos hk (Nat.factorial_pos n);omega
  refine ⟨k*n.factorial+r,?_,by omega,?_⟩
  · by_contra no
    let q := (k*n.factorial+r).minFac
    have prime : q.Prime := Nat.minFac_prime p.ne'
    have d : q ∣ k*n.factorial+r := Nat.minFac_dvd _
    have big : n < q := by
      by_contra! a
      have u := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (prime.dvd_factorial.mpr a) k)).mpr d
      rcases hr with rfl|⟨j,t⟩
      · exact prime.not_dvd_one u
      · have e := (Nat.prime_dvd_prime_iff_eq prime t).mp u
        omega
    exact h q prime big (Nat.minFac_sq_le_self (by omega) no) d
  · rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add le_rfl l

end OMA.R_oeis_a178916_R1_H2_R1

