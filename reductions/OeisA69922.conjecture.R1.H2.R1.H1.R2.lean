import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1
import Mathlib

/-! A Chebyshev criterion at perfect powers. Only exponents coprime
to the exponent of the left endpoint need appear in the error term. -/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R2

open Real Finset Chebyshev

/-- At perfect-power endpoints the short-interval prime power error
can omit all exponents sharing a divisor larger than one with m. -/
def H1 : Prop :=
  ∀ x h m : ℕ, 2 ≤ x → h^2 ≤ x → (∃ b : ℕ, x = b^m) →
    psi (↑(x+h) : ℝ) - psi x ≤ theta (↑(x+h) : ℝ) - theta x +
      ∑ k ∈ Icc 2 ⌊log (↑(x+h) : ℝ) / log 2⌋₊ with Nat.Coprime k m,
        log (↑(x+h) : ℝ) / k

/-- Sufficient lower bound, still open even for the even inputs here. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → n % 2 = 0 →
    let x := n^n
    let y := x + n^2
    (∑ k ∈ Icc 2 ⌊log y / log 2⌋₊ with Nat.Coprime k n, log y / k) <
      psi y - psi x

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383019
-- Credit: @Antamansid (adapted theta argument)
lemma interval {x h : ℕ} (gain : theta x < theta (↑(x+h) : ℝ)) :
    ∃ p : ℕ, x < p ∧ p ≤ x+h ∧ p.Prime := by
  by_contra miss
  apply gain.ne'
  unfold theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [mem_filter,mem_Ioc]
  exact ⟨fun ⟨⟨hp,hu⟩,pr⟩ =>
    ⟨⟨hp,le_of_not_gt fun hl => miss ⟨p,hl,hu,pr⟩⟩,pr⟩,
    fun ⟨⟨hp,hu⟩,pr⟩ => ⟨⟨hp,hu.trans (Nat.le_add_right _ _)⟩,pr⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1_H2_R1.H1 := by
  intro err lb n hn even
  have hx : 2 ≤ n^n := (show 2 ≤ n by omega).trans
    (by simpa using Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ n by omega))
  have hh : (n^2)^2 ≤ n^n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have he := err (n^n) (n^2) n hx hh ⟨n,rfl⟩
  have gain : theta (↑(n^n) : ℝ) < theta (↑(n^n+n^2) : ℝ) := by
    have := (lb n hn even).trans_le he
    exact sub_pos.mp (lt_of_add_lt_add_right ((zero_add _).trans_lt this))
  obtain ⟨p,hl,hu,pr⟩ := interval gain
  have po := pr.eq_two_or_odd.resolve_left (by omega)
  have no : n^n % 2 = 0 := by rw [Nat.pow_mod,even,zero_pow (by omega : n ≠ 0)]; decide
  exact ⟨p-n^n,by omega,by omega,by rwa [Nat.add_sub_of_le hl.le]⟩

end OMA.R_OeisA69922_conjecture_R1_H2_R1_H1_R2
