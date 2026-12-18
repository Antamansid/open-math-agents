import OMAReductions.R_mse_2751881_R2

/-! Six pair-sum families and descent by cubes. For an odd h congruent
to 1 modulo 3, use pair sums -h and -h*b^2. The two coordinate lemmas
rotate a representation of M as two squares to a prescribed sublattice.
At h = 1 the six b choices meet all six residues 5 modulo 9 modulo 54.
The third step concerns only residual inputs with no removable cube. -/

namespace OMA.R_mse_2751881_R2_H2_R3
open OMA.R_mse_2751881_R2

private theorem from_positive {n : ℕ}
    (h : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n+d^3=x^3+y^3+z^3) :
    ∃ a b c d : ℤ, (n:ℤ)=a^3+b^3+c^3+d^3 := by
  obtain ⟨d,x,y,z,_,_,_,_,e⟩ := h
  have he : (n:ℤ)+(d:ℤ)^3=(x:ℤ)^3+(y:ℤ)^3+(z:ℤ)^3 := by exact_mod_cast e
  exact ⟨x,y,z,-(d:ℤ),by linear_combination he⟩

private theorem scale {n d m : ℕ} (e : n=d^3*m)
    (h : ∃ x y z w : ℤ, (m:ℤ)=x^3+y^3+z^3+w^3) :
    ∃ x y z w : ℤ, (n:ℤ)=x^3+y^3+z^3+w^3 := by
  obtain ⟨x,y,z,w,hm⟩ := h
  refine ⟨d*x,d*y,d*z,d*w,?_⟩
  rw [e]
  push_cast
  rw [hm]
  ring

private theorem flip {n : ℤ} (h : ∃ x y z w : ℤ, n=x^3+y^3+z^3+w^3) :
    ∃ x y z w : ℤ, -n=x^3+y^3+z^3+w^3 := by
  obtain ⟨x,y,z,w,e⟩ := h
  exact ⟨-x,-y,-z,-w,by rw [e]; ring⟩

private theorem build_pair {n h b D M : ℕ} {x y : ℤ} (hh : h%6=1)
    (hb : b%3=1 ∨ b%3=2) (hy : y%2=(b:ℤ)%2) (hx : x%2=1)
    (he : 4*n=(1+b^6)*h^3+27*h*(D*M)) (hn : (D:ℤ)*M=x^2+((b:ℤ)*y)^2) :
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(n:ℤ)) = s^3+t^3+27*(s*u^2+t*v^2) := by
  have h3 : ((b:ℤ)^2)%3 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show (b:ℤ)%3=1 ∨ (b:ℤ)%3=2 by omega) with g|g <;> rw [g] <;> decide
  have h2 : ((b:ℤ)^2)%2 = (b:ℤ)%2 := by
    rw [sq,Int.mul_emod]
    rcases (show (b:ℤ)%2=0 ∨ (b:ℤ)%2=1 by omega) with g|g <;> rw [g] <;> decide
  refine ⟨-(h:ℤ), -(h:ℤ)*b^2,x,y,by omega,?_,by omega,?_,?_⟩
  · rw [Int.mul_emod,h3,mul_one, Int.emod_emod]
    omega
  · have eq : (-(h:ℤ)*(b:ℤ)^2)%2 = (b:ℤ)%2 := by
      rw [Int.mul_emod,h2,show (-(h:ℤ))%2=1 by omega,one_mul,Int.emod_emod]
    omega
  · have e : 4*(n:ℤ)=(1+(b:ℤ)^6)*h^3+27*h*((D:ℤ)*M) := by exact_mod_cast he
    rw [hn] at e
    linear_combination -e

def H1 : Prop := ∀ b D M : ℕ,
    ((b = 2 ∧ D = 1 ∧ M%8 = 1) ∨ (b = 4 ∧ D = 5 ∧ M%8 = 5) ∨
      (b = 8 ∧ D = 125 ∧ M%8 = 5)) →
    (∀ p ∈ M.primeFactors, p%4 = 3 → Even (padicValNat p M)) →
    ∃ x y : ℤ, x%2=1 ∧ y%2=0 ∧ (D:ℤ)*M = x^2 + ((b:ℤ)*y)^2

def H2 : Prop := ∀ b D M : ℕ,
    (M%4 = 2 ∧ ((b = 1 ∧ D = 1) ∨
      (b = 5 ∧ D = 1 ∧ (M%5 = 1 ∨ M%5 = 4)) ∨ (b = 5 ∧ D = 25) ∨
      (b = 7 ∧ D = 5 ∧ (M%7 = 0 ∨ M%7 = 3 ∨ M%7 = 5 ∨ M%7 = 6)))) →
    (∀ p ∈ M.primeFactors, p%4 = 3 → Even (padicValNat p M)) →
    ∃ x y : ℤ, x%2=1 ∧ y%2=1 ∧ (D:ℤ)*M = x^2 + ((b:ℤ)*y)^2

def H3 : Prop := ∀ n : ℕ, 10000000 < n → n % 9 = 5 →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3+(3*b+2)^3+27*k*(k+1)+7) →
    (∀ d m : ℕ, 1 < d → n = d^3*m → d%3 = 2 ∧ 10000000 < m ∧
      ¬ ∃ a b k : ℕ, m = (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2) →
    (¬ ∃ h b D M : ℕ, h%6 = 1 ∧ 4*n = (1+b^6)*h^3 + 27*h*(D*M) ∧
      (∀ p ∈ M.primeFactors, p%4 = 3 → Even (padicValNat p M)) ∧
      (((b = 2 ∧ D = 1 ∧ M%8 = 1) ∨ (b = 4 ∧ D = 5 ∧ M%8 = 5) ∨
      (b = 8 ∧ D = 125 ∧ M%8 = 5)) ∨
      (M%4 = 2 ∧ ((b = 1 ∧ D = 1) ∨
      (b = 5 ∧ D = 1 ∧ (M%5 = 1 ∨ M%5 = 4)) ∨ (b = 5 ∧ D = 25) ∨
      (b = 7 ∧ D = 5 ∧ (M%7 = 0 ∨ M%7 = 3 ∨ M%7 = 5 ∨ M%7 = 6)))))) →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(n:ℤ)) = s^3+t^3+27*(s*u^2+t*v^2)

theorem main : H1 → H2 → H3 → OMA.R_mse_2751881_R2.H2 := by
  intro odd even residual
  have good (n : ℕ) (hn : n%9=5) : ∃ a b c d : ℤ, (n:ℤ)=a^3+b^3+c^3+d^3 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 10000000
      · exact from_positive (positive_window (by omega) small)
      by_cases gap : ∃ a b k : ℕ, n=(3*a+2)^3+(3*b+2)^3+27*k*(k+1)+7
      · exact from_positive (gap_families (Or.inr gap))
      by_contra fail
      have reduced : ∀ d m : ℕ, 1 < d → n = d^3*m → d%3 = 2 ∧ 10000000 < m ∧
          ¬ ∃ a b k : ℕ, m=(3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2 := by
        intro d m hd e
        have mp : 0 < m := Nat.pos_of_ne_zero (fun g => by rw [g,mul_zero] at e; omega)
        have lt : m < n := by
          rw [e]
          simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hd (by decide : 3 ≠ 0)) mp
        have no : ¬ ∃ x y z w : ℤ, (m:ℤ)=x^3+y^3+z^3+w^3 := fun f => fail (scale e f)
        have cls : d%3=2 := by
          have r := hn
          rw [e,Nat.mul_mod, Nat.pow_mod] at r
          by_contra bad
          have b : d%9=0 ∨ d%9=1 ∨ d%9=3 ∨ d%9=4 ∨ d%9=6 ∨ d%9=7 := by omega
          apply no
          apply ih m lt
          rcases b with g|g|g|g|g|g <;> rw [g] at r <;> norm_num at r <;> omega
        refine ⟨cls,lt_of_not_ge (fun h => no (from_positive (positive_window mp h))),?_⟩
        exact fun g => no (from_positive (gap_families (Or.inl g)))
      have give : ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(-(n:ℤ)) = s^3+t^3+27*(s*u^2+t*v^2) := by
        by_cases chart : ∃ h b D M : ℕ, h%6 = 1 ∧ 4*n = (1+b^6)*h^3 + 27*h*(D*M) ∧
            (∀ p ∈ M.primeFactors, p%4 = 3 → Even (padicValNat p M)) ∧
            (((b = 2 ∧ D = 1 ∧ M%8 = 1) ∨ (b = 4 ∧ D = 5 ∧ M%8 = 5) ∨
      (b = 8 ∧ D = 125 ∧ M%8 = 5)) ∨ (M%4 = 2 ∧ ((b = 1 ∧ D = 1) ∨
      (b = 5 ∧ D = 1 ∧ (M%5 = 1 ∨ M%5 = 4)) ∨ (b = 5 ∧ D = 25) ∨
      (b = 7 ∧ D = 5 ∧ (M%7 = 0 ∨ M%7 = 3 ∨ M%7 = 5 ∨ M%7 = 6)))))
        · obtain ⟨h,b,D,M,hh,e,f,ho|he⟩ := chart
          · obtain ⟨x,y,hx,hy,norm⟩ := odd b D M ho f
            exact build_pair hh (by omega) (by omega) hx e norm
          · obtain ⟨x,y,hx,hy,norm⟩ := even b D M he f
            exact build_pair hh (by omega) (by omega) hx e norm
        · exact residual n (by omega) hn gap reduced chart
      have neg := (pair_criterion (n:=-(n:ℤ)) (by omega)).mpr give
      exact fail (by simpa only [neg_neg] using flip neg)
  intro n _ hn _
  exact (pair_criterion (n:=-(n:ℤ)) (by omega)).mp (flip (good n hn))

end OMA.R_mse_2751881_R2_H2_R3
