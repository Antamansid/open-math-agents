import OMAReductions.R_oeis_a278937_R1

/-!
OEIS A278937, conjecture of Chai Wah Wu. Remove trailing zeros.
H1 classifies all roots with at most three nonzero digits at any
positions, even without requiring a 3 in the cube. H2 concerns
the remaining roots, for which the exceptional value is necessary.
-/
namespace OMA.R_oeis_a278937_R1_H2_R1

def H1 : Prop :=
  ∀ a b c u v : ℕ, 0 < a → a < 10 → b < 10 → c < 10 → 0 < u → 0 < v →
    (∀ d ∈ Nat.digits 10 ((a + 10^u * (b + 10^v * c)) ^ 3), d ≤ 3) →
    a = 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ b*c = 0

def H2 : Prop :=
  ∀ k : ℕ, ¬ 10 ∣ k →
    (∀ a b c u v : ℕ, 0 < a → a < 10 → b < 10 → c < 10 → 0 < u → 0 < v →
      k ≠ a + 10^u * (b + 10^v * c)) →
    (∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) →
    (∃ d ∈ Nat.digits 10 (k ^ 3), d = 3) → k = 684917

theorem main : H1 → H2 → OMA.R_oeis_a278937_R1.H2 := by
  intro small dense k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro ⟨hl, d, hd, rfl⟩
    have hk : 0 < k := by
      by_contra! h
      simp [show k = 0 by omega] at hd
    by_cases h : 10 ∣ k
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := by omega
      rw [mul_pow, Nat.digits_base_pow_mul (by decide) (by positivity)] at hl hd
      simp only [List.mem_append, List.mem_replicate] at hl hd
      have h3 : 3 ∈ Nat.digits 10 (m^3) := hd.resolve_left (by simp)
      rcases ih m (by omega) ⟨fun d e => hl d (Or.inr e), 3,h3,rfl⟩ with
        ⟨a,b,hab,he⟩ | ⟨j,hj⟩
      · exact Or.inl ⟨a+1,b+1,by omega,by rw [he,pow_succ,pow_succ]; ring⟩
      · exact Or.inr ⟨j+1,by rw [hj,pow_succ]; ring⟩
    by_cases hs : ∃ a b c u v : ℕ, 0 < a ∧ a < 10 ∧ b < 10 ∧ c < 10 ∧
        0 < u ∧ 0 < v ∧ k = a + 10^u * (b + 10^v * c)
    · obtain ⟨a,b,c,u,v,ha,ha',hb,hc,hu,hv,rfl⟩ := hs
      obtain ⟨rfl,hb',hc',hbc⟩ := small a b c u v ha ha' hb hc hu hv hl
      left
      rcases mul_eq_zero.mp hbc with rfl | rfl
      · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · norm_num at hd
        · exact ⟨0,u+v,by omega,by simp [pow_add]⟩
      · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · norm_num at hd
        · exact ⟨0,u,hu,by simp⟩
    push Not at hs
    exact Or.inr ⟨0,by simpa using dense k h hs hl ⟨3,hd,rfl⟩⟩

end OMA.R_oeis_a278937_R1_H2_R1
