import OMAReductions.R_oeis_a261301_R1

/-!
Between two consecutive zeros count the nonunit gcd events. If the
second zero n is composite then no unit run can last as long as R.
At a nonunit step the difference i - a i can at most double plus one.
A potential on the fifteen residues of the sum controls total drift.
In particular a ratio at least 39/25 suffices unconditionally above 3000.
Only short reset intervals with many events require further work.
-/
namespace OMA.R_oeis_a261301_R1_H2_R2
open OMA.S_oeis_a261301

def H1 : Prop :=
  ∀ p n : ℕ, 0 < p → p < n → a p = 0 → a n = 0 →
    (∀ i : ℕ, p < i → i < n → 0 < a i) → ¬ n.Prime →
    let R := Nat.sqrt (2*p+1)
    let h := ((Finset.Ico (p+1) n).filter fun i => 1 < Nat.gcd (a i) i).card
    n-p ≤ (h+1)*R ∧ n ≤ (1+4*R)*2^h ∧
      11*n ≤ 17*p+13+5*n.sqrt ∧ (3000 < n → 25*n < 39*p)

def H2 : Prop :=
  ∀ p n : ℕ, 0 < p → p < n → a p = 0 → a n = 0 →
    (∀ i : ℕ, p < i → i < n → 0 < a i) → 3000 < n →
    let R := Nat.sqrt (2*p+1)
    let h := ((Finset.Ico (p+1) n).filter fun i => 1 < Nat.gcd (a i) i).card
    (h+1)*R < n-p ∨ (1+4*R)*2^h < n ∨ 39*p ≤ 25*n

theorem main : H1 → H2 → OMA.R_oeis_a261301_R1.H2 := by
  intro bound sparse n hn hz
  classical
  let Z := (Finset.Ico 1 n).filter fun i => a i = 0
  have two : a 2 = 0 := by decide
  have hne : Z.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),two⟩⟩
  let p := Z.max' hne
  have hp := Finset.mem_filter.mp (show p ∈ Z from Finset.max'_mem _ _)
  obtain ⟨hp0,hpn⟩ := Finset.mem_Ico.mp hp.1
  have hi : ∀ i : ℕ, p < i → i < n → 0 < a i := by
    intro i hpi hin
    by_contra! h
    have hm : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by omega⟩
    exact (not_le_of_gt hpi) (Finset.le_max' Z i hm)
  by_contra hc
  obtain ⟨h₁,h₂,_,h₃⟩ := bound p n hp0 hpn hp.2 hz hi hc
  rcases sparse p n hp0 hpn hp.2 hz hi hn with h | h | h
  · exact (not_lt_of_ge h₁) h
  · exact (not_lt_of_ge h₂) h
  · exact (not_lt_of_ge h) (h₃ hn)

end OMA.R_oeis_a261301_R1_H2_R2
