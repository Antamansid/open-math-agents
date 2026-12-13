import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1
import Mathlib

/-! Sieve the sparse prime-power targets in the arithmetic branch of
Kourovka 20.51. Test the finite part by controlling the large prime
divisor of r^e-1. For the infinite tail, retain the exact order and a
nontrivial odd cofactor for every proper divisor of the exponent. -/
namespace OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r e p d : ℕ, r.Prime → 3 ≤ e → p.Prime → 0 < d → d < p →
    p*d+1=r^e → (p+d).Prime →
    Odd r ∧ Odd e ∧ 2*e ∣ p-1 ∧ orderOf (r : ZMod p) = e ∧
      ∀ j : ℕ, 0 < j → j < e → j ∣ e →
        ∃ h : ℕ, 3 ≤ h ∧ Odd h ∧ d = (r^j-1)*h ∧ ¬ r ∣ h^2-1

def H2 : Prop :=
  ∀ r e p d : ℕ, r.Prime → Odd r → 3 ≤ e → Odd e → p.Prime → d < p →
    p*d+1=r^e → (p+d).Prime → r^e ≤ 1000000000000 →
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s ≤ 67 ∧ s < p+d ∧ (s*(p+d-s)+1).Prime

def H3 : Prop :=
  ∀ r e p d : ℕ, r.Prime → 3 ≤ e → p.Prime → 0 < d → d < p →
    p*d+1=r^e → (p+d).Prime → 1000000000000 < r^e →
    Odd r → Odd e → 2*e ∣ p-1 → orderOf (r : ZMod p) = e →
    (∀ j : ℕ, 0 < j → j < e → j ∣ e →
        ∃ h : ℕ, 3 ≤ h ∧ Odd h ∧ d = (r^j-1)*h ∧ ¬ r ∣ h^2-1) →
    ∃ s : ℕ, s.Prime ∧ Odd s ∧ s < p+d ∧ (s*(p+d-s)+1).Prime

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1.H2 := by
  intro sieve finite tail r e p d hr he hp hd lt eq ht
  obtain ⟨ro,eo,div,ord,all⟩ := sieve r e p d hr he hp hd lt eq ht
  by_cases sm : r^e ≤ 1000000000000
  · obtain ⟨s,a,b,_,c,f⟩ := finite r e p d hr ro he eo hp lt eq ht sm
    exact ⟨s,a,b,c,f⟩
  exact tail r e p d hr he hp hd lt eq ht (by omega) ro eo div ord all

end OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1

