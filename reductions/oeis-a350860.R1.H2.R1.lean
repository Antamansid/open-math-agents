import OMAReductions.R_oeis_a350860_R1

/-! Compare with the exceptional set in Sun's conjecture on OEIS A214891.
All eight proposed primitive exceptions have explicit representations with
the coefficient 81. Multiplication by sixteen preserves a representation.
Only additional primitive exceptions could need new witnesses. -/
namespace OMA.R_oeis_a350860_R1_H2_R1

private theorem rescue {n : ℕ} (h : n ∈ [23,44,71,79,184,519,599,4024]) :
    ∃ w x y z : ℕ, 81*n=81*w^4+x^4+y^2+z^2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,1,10,41,rfl⟩
  · exact ⟨1,1,1,59,rfl⟩
  · exact ⟨1,1,38,65,rfl⟩
  · exact ⟨1,1,29,74,rfl⟩
  · exact ⟨0,2,2,122,rfl⟩
  · exact ⟨1,1,74,191,rfl⟩
  · exact ⟨1,1,94,199,rfl⟩
  · exact ⟨0,10,10,562,rfl⟩

/-- Classify the primitive exceptions to the ordinary form in a finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 16777216 → ¬ 16 ∣ n →
    ((¬∃ w x y z : ℕ, n=w^4+x^4+y^2+z^2) ↔ n ∈ [23,44,71,79,184,519,599,4024])

/-- For any additional primitive exception, remove the obstruction at primes
congruent to three modulo four by varying the numerator fourth power. -/
def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬ 16 ∣ n →
    (∀ a b : ℕ, a^4+b^4 ≤ n →
      ∃ q ∈ (n-(a^4+b^4)).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (n-(a^4+b^4)))) →
    ∃ w x : ℕ, ¬ 3 ∣ x ∧ 81*w^4+x^4 ≤ 81*n ∧
      ∀ q ∈ (81*n-(81*w^4+x^4)).primeFactors, q%4=3 →
        Even (padicValNat q (81*n-(81*w^4+x^4)))

theorem main : H1 → H2 → OMA.R_oeis_a350860_R1.H2 := by
  intro small tail n hn
  clear hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n
      exact ⟨0,0,0,0,rfl⟩
    by_cases d : 16 ∣ n
    · obtain ⟨m,rfl⟩ := d
      obtain ⟨w,x,y,z,e⟩ := ih m (by omega)
      exact ⟨2*w,2*x,4*y,4*z,by linarith only [e]⟩
    by_cases rep : ∃ w x y z : ℕ, n=w^4+x^4+y^2+z^2
    · obtain ⟨w,x,y,z,rfl⟩ := rep
      exact ⟨w,3*x,9*y,9*z,by ring⟩
    by_cases sm : n < 16777216
    · exact rescue ((small n sm d).mp rep)
    have bad (a b : ℕ) (u : a^4+b^4 ≤ n) :
        ∃ q ∈ (n-(a^4+b^4)).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (n-(a^4+b^4))) := by
      by_contra! h
      obtain ⟨y,z,e⟩ := Nat.eq_sq_add_sq_iff.mpr h
      exact rep ⟨a,b,y,z,by omega⟩
    obtain ⟨w,x,_,le,pass⟩ := tail n (by omega) d bad
    obtain ⟨y,z,e⟩ := Nat.eq_sq_add_sq_iff.mpr pass
    exact ⟨w,x,y,z,by omega⟩

end OMA.R_oeis_a350860_R1_H2_R1

