import OMAReductions.R_mo_489584_R1

/-!
A finite obstruction criterion. At a tied prefix optimum for n ≤ 2v,
at most one coin above the prefix cutoff v fits. Among all later coins
the winning remainder must be strictly cheaper than every rival remainder.
The two difference tests and idea of a finite horizon are from the
MathOverflow question and the LTS notes of @para1lel, 922857 through 923148.
A horizon may depend on the initial departure. No fixed linear bound is assumed.
-/

open OMA.S_mo_489584
namespace OMA.R_mo_489584_R1_H1_R1

/-- Prefix constraints on every finite truncation of an admissible set. -/
def H1 : Prop :=
  ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) →
    (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) → UniqueSSR S →
    ∀ H : ℕ, let T := {a : ℕ | a ∈ S ∧ a ≤ H}
    (∀ x y z d : ℕ, x < y → y < z → 0 < d → x ∈ T → x+d ∈ T →
        y ∈ T → y+d ∈ T → z ∈ T → z+d ∈ T → False) ∧
    (∀ x y d : ℕ, x < y → 0 < d → d ∈ T → x ∈ T → x+d ∈ T →
        y ∈ T → y+d ∈ T → False) ∧
    (∀ v n : ℕ, v < n → n ≤ 2*v → n ≤ H →
      let P := {a : ℕ | a ∈ T ∧ a ≤ v}
      ∀ L R : Multiset ℕ, IsRep P n L → IsRep P n R → L ≠ R → L.card = R.card →
        (∀ M, IsRep P n M → L.card ≤ M.card) →
        ∃ y ∈ T, v < y ∧ y ≤ n ∧ ∃ A : Multiset ℕ,
          IsRep P (n-y) A ∧ A.card+1 < L.card ∧
          ∀ z ∈ T, v < z → z ≤ n → z ≠ y →
            ∀ B, IsRep P (n-z) B → A.card < B.card)

/-- For each odd first departure there is a finite window without any
compatible set of coins. All representation tests involve sums at most H. -/
def H2 : Prop :=
  ∀ k x : ℕ, 3 ≤ k → Odd x → 2^k < x → x < 2^(k+1) →
  ∃ H : ℕ, x ≤ H ∧ ∀ T : Set ℕ,
    (∀ a ∈ T, 0 < a ∧ a ≤ H) → (∀ i ≤ k, 2^i ∈ T) → x ∈ T →
    (∀ a ∈ T, a < x → ∃ i ≤ k, a = 2^i) →
    (∀ v ∈ T, 2*v ≤ H → ∃ w ∈ T, v < w ∧ w ≤ 2*v) →
    (∀ x y z d : ℕ, x < y → y < z → 0 < d → x ∈ T → x+d ∈ T →
        y ∈ T → y+d ∈ T → z ∈ T → z+d ∈ T → False) →
    (∀ x y d : ℕ, x < y → 0 < d → d ∈ T → x ∈ T → x+d ∈ T →
        y ∈ T → y+d ∈ T → False) →
    (∀ v n : ℕ, v < n → n ≤ 2*v → n ≤ H →
      let P := {a : ℕ | a ∈ T ∧ a ≤ v}
      ∀ L R : Multiset ℕ, IsRep P n L → IsRep P n R → L ≠ R → L.card = R.card →
        (∀ M, IsRep P n M → L.card ≤ M.card) →
        ∃ y ∈ T, v < y ∧ y ≤ n ∧ ∃ A : Multiset ℕ,
          IsRep P (n-y) A ∧ A.card+1 < L.card ∧
          ∀ z ∈ T, v < z → z ≤ n → z ≠ y →
            ∀ B, IsRep P (n-z) B → A.card < B.card) →
    False

theorem main : H1 → H2 → OMA.R_mo_489584_R1.H1 := by
  intro rules finite S h k q hk _ l r pref first _ _ _ _ hx
  obtain ⟨pos,ratio,gap,uni⟩ := h
  obtain ⟨H,cap,stop⟩ := finite k (2*q+1) hk ⟨q,rfl⟩ l r
  let T := {a : ℕ | a ∈ S ∧ a ≤ H}
  obtain ⟨one,two,three⟩ := rules S pos gap uni H
  refine stop T (fun a ha => ⟨pos a ha.1,ha.2⟩) ?_ ⟨hx,cap⟩
    (fun a ha => first a ha.1) ?_ one two three
  · intro i hi
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
    exact ⟨pref i hi,by omega⟩
  · intro v hv hH
    obtain ⟨w,hw,g,e⟩ := ratio v hv.1
    exact ⟨w,⟨hw,e.trans hH⟩,g,e⟩

end OMA.R_mo_489584_R1_H1_R1

