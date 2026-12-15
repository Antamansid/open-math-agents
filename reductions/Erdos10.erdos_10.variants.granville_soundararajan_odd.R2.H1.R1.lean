import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2

/-! A bounded alphabet for the entire odd prefix. The tail still allows
three summands, with arbitrary nonnegative exponents. -/
namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 1048576 →
    ∃ p a b : ℕ, p.Prime ∧ a ≤ 14 ∧ b ≤ 14 ∧
      p + (if a = 0 then 0 else 2^a) + (if b = 0 then 0 else 2^b) = n

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 1048576 ≤ n → ¬ n.Prime → n ∈ Erdos10.sumPrimeAndTwoPows 3

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2.H1 := by
  intro small tail n hn low comp
  by_cases lt : n < 1048576
  swap
  · exact tail n hn (by omega) comp
  obtain ⟨p,a,b,hp,_,_,eq⟩ := small n (Nat.odd_iff.mpr (by omega)) (by omega) lt
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨p,0,hp,by simp, by simpa [ha,hb] using eq⟩
    exact ⟨p,b ::ₘ 0,hp,by simp, by simpa [ha,hb] using eq⟩
  by_cases hb : b = 0
  · exact ⟨p,a ::ₘ 0,hp,by simp, by simpa [ha,hb] using eq⟩
  exact ⟨p,a ::ₘ b ::ₘ 0,hp,by simp, by simpa [ha,hb,add_assoc] using eq⟩

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2_H1_R1
