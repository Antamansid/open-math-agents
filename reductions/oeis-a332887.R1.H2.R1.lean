import OMAReductions.R_oeis_a332887_R1
import Mathlib

/-!
Only pairs separated by a square-root scale gap need be considered.
H1 bounds the partition function using a finite Euler product.
H2 charges every near divisibility to a doubling in a monotone sequence.
Together they handle the entire moving strip n-j ≤ √X/(15c).
-/
namespace OMA.R_oeis_a332887_R1_H2_R1
open OMA.S_oeis_a332887 Finset
open scoped Classical

def H1 : Prop :=
  Monotone partitionNumber ∧ (∀ n, 0 < partitionNumber n) ∧
  ∀ X : ℕ, 0 < X → Real.log (partitionNumber X) ≤ 371/100 * Real.log 2 * Real.sqrt X

def H2 : Prop :=
  ∀ f : ℕ → ℕ, Monotone f → (∀ n, 0 < f n) →
    ∀ X H : ℕ, 0 < X → Real.log (f X) ≤ 371/100 * Real.log 2 * Real.sqrt X →
    (((range X).filter (fun n => 2 * f (n-H) ≤ f n)).card : ℝ) ≤
      371/100 * H * Real.sqrt X

def H3 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (4*c) * ((range X).filter fun n =>
      ∃ j : ℕ, B ≤ j ∧ Real.sqrt X < (15:ℝ)*c*((n-j:ℕ):ℝ) ∧
        1 < partitionNumber j ∧ partitionNumber j < partitionNumber n ∧
          partitionNumber j ∣ partitionNumber n).card ≤ X

theorem main : H1 → H2 → H3 → OMA.R_oeis_a332887_R1.H2 := by
  rintro ⟨mono,hp,hlog⟩ jumps far c hc
  obtain ⟨B₀,hB⟩ := far c hc
  refine ⟨B₀,?_⟩
  intro B h
  obtain ⟨X₀,hX⟩ := hB B h
  refine ⟨X₀+1,?_⟩
  intro X hx
  let f := partitionNumber
  let H := ⌊Real.sqrt X / (15*c)⌋₊
  let D := (range X).filter fun n => 2 * f (n-H) ≤ f n
  let T := (range X).filter fun n =>
      ∃ j : ℕ, B ≤ j ∧ Real.sqrt X < (15:ℝ)*c*((n-j:ℕ):ℝ) ∧
        1 < f j ∧ f j < f n ∧ f j ∣ f n
  let A := (range X).filter fun n =>
      ∃ j : ℕ, B ≤ j ∧ 1 < f j ∧ f j < f n ∧ f j ∣ f n
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have sub : A ⊆ D ∪ T := by
    intro n hn
    obtain ⟨hr,j,hj,h1,hl,hd⟩ := mem_filter.mp hn
    by_cases hfar : Real.sqrt X < (15:ℝ)*c*((n-j:ℕ):ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,j,hj,hfar,h1,hl,hd⟩)
    have hgap : n-j ≤ H := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact le_of_not_gt hfar))
    have h2 : 2 * f j ≤ f n := by
      obtain ⟨b,hb⟩ := hd
      have hb' : 2 ≤ b := by
        by_contra! hsmall
        have hle := Nat.mul_le_mul_left (f j) (show b ≤ 1 by omega)
        omega
      rw [hb,mul_comm 2]
      exact Nat.mul_le_mul_left _ hb'
    exact mem_union_left _ (mem_filter.mpr ⟨hr,(Nat.mul_le_mul_left 2
      (mono (by omega : n-H ≤ j))).trans h2⟩)
  have ht : 4*c*T.card ≤ X := hX X (by omega)
  have hj : (D.card:ℝ) ≤ 371/100*H*Real.sqrt X :=
    jumps f mono hp X H (by omega) (hlog X (by omega))
  have hh : (H:ℝ) * (15*c) ≤ Real.sqrt X :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hd : 4*c*D.card ≤ X := by
    suffices (4:ℝ)*c*D.card ≤ X by exact_mod_cast this
    calc
      _ ≤ 4*c*(371/100*H*Real.sqrt X) := by gcongr
      _ ≤ 4*c*((15/4)*H*Real.sqrt X) := by
        gcongr 4 * _ * (?_ * _ * _)
        norm_num
      _ = ((H:ℝ)*(15*c))*Real.sqrt X := by ring
      _ ≤ Real.sqrt X * Real.sqrt X := by gcongr
      _ = _ := Real.mul_self_sqrt (by positivity)
  have he := Nat.mul_le_mul_left (2*c) ((card_le_card sub).trans (card_union_le _ _))
  change 2*c*A.card ≤ X
  nlinarith only [he,ht,hd]

end OMA.R_oeis_a332887_R1_H2_R1
