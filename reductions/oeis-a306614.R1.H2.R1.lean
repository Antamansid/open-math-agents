import OMAReductions.R_oeis_a306614_R1

/-!
For the Big 1-3-5 conjecture check all inputs below 2^24, then
look for a square of residue 1 modulo 8 after removing three
squares with square discriminants. The latter is a stronger tail
condition since the unrestricted square is now required to be odd.
-/

namespace OMA.R_oeis_a306614_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n < 16777216 → ¬ 8 ∣ n →
    ∃ w x y z : ℤ, 0 < w ∧ 0 ≤ x ∧ (n : ℤ) =
      w ^ 2 + (x * (x + 1) / 2) ^ 2 + (y * (3 * y + 1) / 2) ^ 2 +
      (z * (5 * z + 1) / 2) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → ¬ 8 ∣ n →
    ∃ a b c d : ℕ, n = d + a^2 + b^2 + c^2 ∧ d % 8 = 1 ∧
      IsSquare d ∧ IsSquare (8*a+1) ∧ IsSquare (24*b+1) ∧ IsSquare (40*c+1)

lemma shape {m a : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5)
    (hs : IsSquare (8*m*a+1)) :
    ∃ x : ℤ, (m=1 → 0 ≤ x) ∧ x*((m:ℤ)*x+1)/2 = (a:ℤ) := by
  obtain ⟨r,hr⟩ := hs
  have hh : r*r % (2*m) = 1 := by
    rw [← hr,show 8*m*a+1 = 1+(2*m)*(4*a) by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have he : r%(2*m) = 1 ∨ r%(2*m) = 2*m-1 := by
    rw [Nat.mul_mod] at hh
    have hu := Nat.mod_lt r (show 0 < 2*m by omega)
    generalize r % (2*m) = z at hh hu ⊢
    rcases hm with rfl|rfl|rfl <;> norm_num at hu <;> interval_cases z <;> revert hh <;> decide
  have hy : ∃ t : ℤ, ((t= r) ∨ (t= -(r:ℤ) ∧ m ≠ 1)) ∧ (2*(m:ℤ)) ∣ t-1 := by
    by_cases hr1 : r%(2*m) = 1
    · refine ⟨r,Or.inl rfl,?_⟩
      have hh := Nat.mod_add_div r (2*m)
      rw [hr1] at hh
      refine ⟨(r/(2*m):ℕ),?_⟩
      exact_mod_cast (show (r:ℤ)-1=(2*(m:ℤ))*↑(r/(2*m)) by
        have hcast := congrArg (fun z : ℕ => (z:ℤ)) hh
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hcast
        linarith)
    · have hnot : m ≠ 1 := by rintro rfl; omega
      refine ⟨-(r:ℤ),Or.inr ⟨rfl,hnot⟩,?_⟩
      have he' : r+1 = 2*m * (r/(2*m)+1) := by
        rw [mul_add,mul_one]
        have := Nat.mod_add_div r (2*m)
        omega
      have hc := congrArg (fun z : ℕ => (z:ℤ)) he'
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hc
      exact ⟨-(↑(r/(2*m))+1),by linarith⟩
  obtain ⟨t,ht,x,hx⟩ := hy
  have ht2 : t^2 = (r:ℤ)*r := by rcases ht with h|⟨h,_⟩ <;> rw [h] <;> ring
  have ht' : t = 2*(m:ℤ)*x+1 := by linarith
  have hr' := congrArg (fun z : ℕ => (z:ℤ)) hr
  push_cast at hr'
  have eq : x*((m:ℤ)*x+1) = 2*(a:ℤ) := by
    rw [ht'] at ht2
    apply mul_left_cancel₀ (by omega : (4:ℤ)*m ≠ 0)
    linear_combination ht2 - hr'
  refine ⟨x,?_,by rw [eq]; omega⟩
  rintro rfl
  rcases ht with h|⟨_,h⟩
  · norm_num at hx; omega
  · contradiction

theorem main : H1 → H2 → OMA.R_oeis_a306614_R1.H2 := by
  intro small large n _ _ h
  by_cases hn : n < 16777216
  · exact small n hn h
  obtain ⟨a,b,c,_,he,hd,⟨w,rfl⟩,ha,hb,hc⟩ := large n (by omega) h
  have hw : w ≠ 0 := by intro hz; simp [hz] at hd
  obtain ⟨x,hx,hxa⟩ := shape (m:=1) (a:=a) (by decide) ha
  obtain ⟨y,_,hyb⟩ := shape (m:=3) (a:=b) (by decide) hb
  obtain ⟨z,_,hzc⟩ := shape (m:=5) (a:=c) (by decide) hc
  norm_num at hxa hyb hzc
  refine ⟨w,x,y,z,by omega,hx rfl,?_⟩
  rw [hxa,hyb,hzc,sq (w:ℤ)]
  exact_mod_cast he

end OMA.R_oeis_a306614_R1_H2_R1
