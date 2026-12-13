import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R1.H1 := by
  intro S P w c pos mass cap d hd μ budgets
  by_contra! full
  have bound (p : ℕ) (hp : p ∈ P) : (∑ m ∈ S, μ p (m%p)*w m) ≤ d*c p := by
    calc
      _ = ∑ m ∈ S, ∑ b ∈ range p, μ p b * (if m%p=b then w m else 0) := by
        apply sum_congr rfl
        intro m _
        simp [mul_ite,Nat.mod_lt _ (pos p hp)]
      _ = ∑ b ∈ range p, μ p b * ∑ m ∈ S, (if m%p=b then w m else 0) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ ∑ b ∈ range p, μ p b * c p :=
        sum_le_sum fun b hb => Nat.mul_le_mul_left _ (cap p hp b (mem_range.mp hb))
      _ ≤ d*c p := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (budgets p hp)
  have impossible : d*(∑ m ∈ S, w m) ≤ d*(∑ p ∈ P, c p) := by
    rw [mul_sum,mul_sum]
    calc
      _ ≤ ∑ m ∈ S, (∑ p ∈ P, μ p (m%p))*w m :=
        sum_le_sum fun m hm => Nat.mul_le_mul_right _ (full m hm)
      _ = ∑ p ∈ P, ∑ m ∈ S, μ p (m%p)*w m := by simp only [sum_mul]; rw [sum_comm]
      _ ≤ _ := sum_le_sum bound
  exact (Nat.mul_lt_mul_of_pos_left mass hd).not_ge impossible

