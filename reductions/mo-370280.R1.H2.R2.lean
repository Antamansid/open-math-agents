import OMAReductions.R_mo_370280_R1
import Mathlib

/-!
Digit lifting in the parameter rather than the index.
For a fixed odd index n, any passing parameter c is reconstructed
modulo every p^(s+1) dividing n from its first digit d modulo p.
The imaginary sign is tested only at the first digit. The real part
is evaluated using a parameter lifted one digit less than the modulus.
-/

namespace OMA.R_mo_370280_R1_H2_R2

open OMA.S_mo_370280

def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ c : ℤ,
    ((chebyshevValue c n).re ≡ 1 [ZMOD n] ∧ (chebyshevValue c n).im ≡ -1 [ZMOD n]) ↔
    ∀ p s : ℕ, p.Prime → p^(s+1) ∣ n →
      let d := c % (p:ℤ)
      let F := fun x : ℤ => x*(chebyshevValue x n).im^2
      IsCoprime (2*c) (p:ℤ) ∧ c ≡ F^[s] d [ZMOD (p:ℤ)^(s+1)] ∧
      (chebyshevValue d n).im ≡ -1 [ZMOD p] ∧
      (chebyshevValue (F^[s-1] d) n).re ≡ 1 [ZMOD (p:ℤ)^(s+1)]

def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬Squarefree n → ¬IsSquare n → ¬n.Prime →
    let c : ℤ := leastNonResidue n
    (∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p*m ∧ jacobiSym c p = -1 ∧
      (chebyshevValue c m).re ≡ 1 [ZMOD p] ∧ (chebyshevValue c m).im ≡ 1 [ZMOD p]) →
    ∃ p s : ℕ, p.Prime ∧ p^(s+1) ∣ n ∧
      ¬ (let d := c % (p:ℤ)
         let F := fun x : ℤ => x*(chebyshevValue x n).im^2
         IsCoprime (2*c) (p:ℤ) ∧ c ≡ F^[s] d [ZMOD (p:ℤ)^(s+1)] ∧
         (chebyshevValue d n).im ≡ -1 [ZMOD p] ∧
         (chebyshevValue (F^[s-1] d) n).re ≡ 1 [ZMOD (p:ℤ)^(s+1)])

theorem main : H1 → H2 → OMA.R_mo_370280_R1.H2 := by
  intro criterion residual n hn hsf hsq hnp inert pass
  obtain ⟨p,s,hp,hs,hbad⟩ := residual n hn hsf hsq hnp inert
  exact hbad ((criterion n hn (leastNonResidue n)).mp pass p s hp hs)

end OMA.R_mo_370280_R1_H2_R2
