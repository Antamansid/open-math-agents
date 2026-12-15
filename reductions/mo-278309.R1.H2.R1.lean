import OMAReductions.R_mo_278309_R1

/-!
Prime-power support in the triangular half of a diagonal box.
Its nonsquare composite part is at most logarithmic. Indeed each
odd exponent ≥ 3 gives at most one base, and the norm is injective.
-/
namespace OMA.R_mo_278309_R1_H2_R1
open Finset

def H1 : Prop := ∀ n h : ℕ, 0 < n → h^2 ≤ n →
    ∀ a b c d : ℕ, n ≤ a → a ≤ b → b ≤ n+h → n ≤ c → c ≤ d → d ≤ n+h →
    a^2+b^2 = c^2+d^2 → a = c ∧ b = d

def H2 : Prop := ∀ n h : ℕ, 0 < h → (8*h)^3 ≤ n →
    ∀ k : ℕ, 3 ≤ k → ∀ p q : ℕ, 2*n^2 ≤ p^k → q^k ≤ 2*(n+h)^2 → q ≤ p

/-- Remaining prime-power support estimate. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ h : ℕ, 0 < h ∧ (8*h)^3 ≤ n ∧ (h : ℝ) ≤ (n : ℝ)^ε ∧
      ∃ A : Finset (ℕ × ℕ), Nat.log 2 (2*(n+h)^2) / 2 < A.card ∧
        ∀ t ∈ A, n ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.2 ≤ n+h ∧
          IsPrimePow (t.1^2+t.2^2) ∧ ¬ IsSquare (t.1^2+t.2^2)

theorem main : H1 → H2 → H3 → OMA.R_mo_278309_R1.H2 := by
  intro unique sep many ε eps
  obtain ⟨N,tail⟩ := many ε eps
  refine ⟨N,?_⟩
  intro n hn'
  obtain ⟨h,hh,hn,side,A,count,box⟩ := tail n hn'
  by_contra fail
  have composite (t) (ht : t ∈ A) : ¬ (t.1^2+t.2^2).Prime := by
    intro prime
    obtain ⟨a,b,c,_⟩ := box t ht
    have top : (t.2 : ℝ) ≤ n + (n : ℝ)^ε := by
      exact (show (t.2 : ℝ) ≤ n + (h : ℝ) by exact_mod_cast c).trans (by linarith)
    exact fail ⟨t.1,t.2,a,(Nat.cast_le.mpr b).trans top,a.trans b,top,prime⟩
  let norm : ℕ × ℕ → ℕ := fun t => t.1^2+t.2^2
  let M := Nat.log 2 (2*(n+h)^2)
  have h2 : h^2 ≤ n := by
    refine le_trans ?_ hn
    exact (Nat.pow_le_pow_right hh (show 2 ≤ 3 by decide)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) h2
  have limits (t) (ht : t ∈ A) : 2*n^2 ≤ norm t ∧ norm t ≤ 2*(n+h)^2 := by
    obtain ⟨a,b,c,_⟩ := box t ht
    unfold norm
    constructor
    · rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left (a.trans b) _)
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left (b.trans c) _) (Nat.pow_le_pow_left c _)
  have ex (t) (ht : t ∈ A) : ∃ k : ℕ, k ≤ M ∧ 3 ≤ k ∧ k % 2 = 1 ∧ ∃ p : ℕ, norm t = p^k := by
    obtain ⟨_,_,_,hp,ns⟩ := box t ht
    obtain ⟨k,le,pos,p,_,eq,prime⟩ := (isPrimePow_nat_iff_bounded_log _).mp hp
    have odd : k % 2 = 1 := by
      by_contra e
      apply ns
      refine ⟨p^(k/2),?_⟩
      rw [eq,← pow_add,show k/2+k/2 = k by omega]
    have ne : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at eq
      exact composite t ht (eq.symm ▸ prime)
    exact ⟨k,le.trans (Nat.log_mono_right (limits t ht).2),by omega,odd,p,eq⟩
  choose k hk using ex
  let f : ℕ × ℕ → ℕ := fun t => if ht : t ∈ A then k t ht else 0
  have F (t) (ht : t ∈ A) : f t ≤ M ∧ 3 ≤ f t ∧ f t % 2 = 1 ∧ ∃ p : ℕ, norm t = p^(f t) := by
    simpa only [f,dif_pos ht] using hk t ht
  have size : A.card ≤ (Icc 1 (M/2)).card := by
    apply card_le_card_of_injOn (fun t => f t / 2)
    · intro t ht
      obtain ⟨a,b,_⟩ := F t ht
      apply mem_Icc.mpr
      change 1 ≤ f t / 2 ∧ f t / 2 ≤ M / 2
      omega
    intro u hu v hv eq
    change f u / 2 = f v / 2 at eq
    obtain ⟨_,lo,U,p,P⟩ := F u hu
    obtain ⟨_,_,V,q,Q⟩ := F v hv
    rw [show f v = f u by omega] at Q
    have I := limits u hu
    have J := limits v hv
    rw [P] at I
    rw [Q] at J
    have same := Nat.le_antisymm (sep n h hh hn _ lo q p J.1 I.2) (sep n h hh hn _ lo p q I.1 J.2)
    obtain ⟨a,b,c,_⟩ := box u hu
    obtain ⟨d,e,g,_⟩ := box v hv
    have E : norm u = norm v := by rw [P,Q,same]
    exact Prod.ext_iff.mpr (unique n h hn0 h2 _ _ _ _ a b c d e g E)
  rw [Nat.card_Icc] at size
  change M/2 < A.card at count
  omega

end OMA.R_mo_278309_R1_H2_R1
