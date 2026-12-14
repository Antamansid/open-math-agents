import FormalConjectures.OEIS.«214497»
import Mathlib

/-!
Interval certificates and adjacent records of divisibility by two.
The record idea is due to @aptimass (LTS notes 793903 and 796822).
H2 only asks for unbounded valuations, with no bound on size. H3
only tests a jump when the least qualifying midpoint has exactly
valuation n, and only if the next midpoint already exists.
-/
namespace OMA.R_OeisA214497_conjecture_R2

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 4096 →
    ∃ c : ℕ, 2^n ∣ c ∧ c ≤ 6^n ∧ (c-1).Prime ∧ (c+1).Prime

def H2 : Prop :=
  ∀ n : ℕ, ∃ c : ℕ, 2^n ∣ c ∧ (c-1).Prime ∧ (c+1).Prime

def H3 : Prop :=
  ∀ n x y : ℕ, 4096 ≤ n →
    2^n ∣ x → ¬ 2^(n+1) ∣ x → (x-1).Prime → (x+1).Prime → x ≤ 6^n →
    (∀ z : ℕ, 2^n ∣ z → (z-1).Prime → (z+1).Prime → x ≤ z) →
    2^(n+1) ∣ y → (y-1).Prime → (y+1).Prime →
    (∀ z : ℕ, 2^(n+1) ∣ z → (z-1).Prime → (z+1).Prime → y ≤ z) →
    y ≤ 6^(n+1)

theorem main : H1 → H2 → H3 → type_of% @OeisA214497.conjecture := by
  classical
  intro small existsPair jump
  let c (n : ℕ) := Nat.find (existsPair n)
  have hc (n : ℕ) : 2^n ∣ c n ∧ (c n-1).Prime ∧ (c n+1).Prime :=
    Nat.find_spec (existsPair n)
  have least (n z : ℕ) (hd : 2^n ∣ z) (hl : (z-1).Prime) (hu : (z+1).Prime) :
      c n ≤ z := Nat.find_min' (existsPair n) ⟨hd,hl,hu⟩
  have bound (n : ℕ) (hn : 0 < n) : c n ≤ 6^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n+1 ≤ 4096
      · obtain ⟨m,hd,hb,hl,hu⟩ := small _ hn h
        exact (least _ _ hd hl hu).trans hb
      obtain ⟨hd,hl,hu⟩ := hc n
      have hb := ih (by omega)
      by_cases hnext : 2^(n+1) ∣ c n
      · exact (least _ _ hnext hl hu).trans
          (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      obtain ⟨hd',hl',hu'⟩ := hc (n+1)
      exact jump n (c n) (c (n+1)) (by omega) hd hnext hl hu hb (least n)
        hd' hl' hu' (least _)
  intro n hn
  obtain ⟨hd,hl,hu⟩ := hc n
  obtain ⟨m,hm⟩ := hd
  have hb := bound n hn
  have hp := hl.two_le
  have hpos : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < 2^n*m)
  have hle : m ≤ 3^n := by
    rw [hm,show (6:ℕ) = 2*3 by decide,mul_pow] at hb
    exact Nat.le_of_mul_le_mul_left hb (by positivity)
  have hx : (3^n-(3^n-m))*2^n = c n := by rw [Nat.sub_sub_self hle,mul_comm,← hm]
  unfold OeisA214497.a
  apply List.find?_isSome.mpr
  refine ⟨3^n-m,List.mem_range.mpr (by omega),?_⟩
  simp only [hx,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hl,hu⟩

end OMA.R_OeisA214497_conjecture_R2
