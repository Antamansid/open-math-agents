import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1
import Mathlib

/-!
For density D, exclude epsilon > (1-(1-exp(-D))/D)/8 even for unbounded
refuters. Pick one clause per distinct first variable and satisfy it
by its first sign. The residual signs and the number of unseen variables
have linear variance. The fraction a sound refuter accepts is O(1/n).
This complements the prefix reduction in PR 283383 without assuming
any majority conjecture at density six. H3 is the remaining region.
-/
namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2
open Finset OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

private theorem bound (occ : ∀ (n m : ℕ), 2 ≤ n →
    ∀ Δ c : ℚ, 0 < Δ → (m:ℚ) ≤ Δ*n →
    (c:ℝ) < (1-Real.exp (-Δ))/Δ →
    ∃ u : ℚ, c*m ≤ u ∧
      ∑ v : Fin m → Fin 3 → Fin n, (((univ.image fun j => v j 0).card : ℚ) - u)^2 ≤
        (n:ℚ) * Fintype.card (Fin m → Fin 3 → Fin n))
    (sgn : ∀ (n m : ℕ) (v : Fin m → Fin 3 → Fin n),
    ∃ a : (Fin m → Fin 3 → Bool) → Fin n → Bool, ∑ s : Fin m → Fin 3 → Bool,
      (8*((m:ℚ)-numSat (fun j k => (v j k,s j k)) (a s)) -
        (m-(univ.image fun j => v j 0).card : ℚ))^2 ≤
          (m:ℚ)*(7*Fintype.card (Fin m → Fin 3 → Bool)))
    (n m : ℕ) (hn : 2 ≤ n) (Δ c ε : ℚ) (hd : 0 < Δ) (hm : (m:ℚ) ≤ Δ*n)
    (hc : (c:ℝ) < (1-Real.exp (-Δ))/Δ) (hg : 0 < 8*ε-1+c)
    (P : (Fin m → Fin 3 → Fin n × Bool) → Bool)
    (hs : ∀ I, (∃ a, (1-ε)*m ≤ (numSat I a : ℚ)) → P I = false) :
    ((8*ε-1+c)*m)^2 * (#{I | P I = true} : ℚ) ≤
      (2*n+14*m:ℚ) * Fintype.card (Fin m → Fin 3 → Fin n × Bool) := by
  let V := Fin m → Fin 3 → Fin n
  let B := Fin m → Fin 3 → Bool
  let e : V × B ≃ (Fin m → Fin 3 → Fin n × Bool) := {
    toFun := fun z j k => (z.1 j k,z.2 j k)
    invFun := fun I => (fun j k => (I j k).1,fun j k => (I j k).2)
    left_inv := by intro z; rfl
    right_inv := by intro I; rfl
  }
  obtain ⟨u,hu,ho⟩ := occ n m hn Δ c hd hm hc
  let d := fun v : V => ((univ.image fun j => v j 0).card : ℚ) - u
  let g := (8*ε-1+c)*m
  let w := fun I => if P I = true then (1:ℚ) else 0
  have row (v : V) :
      ∑ s : B, g^2 * w (e (v,s)) ≤ (2*(d v)^2 + 14*m)*Fintype.card B := by
    obtain ⟨a,ha⟩ := sgn n m v
    let r := fun s : B => 8*((m:ℚ)-numSat (e (v,s)) (a s)) -
      (m-(univ.image fun j => v j 0).card : ℚ)
    change ∑ s : B, (r s)^2 ≤ (m:ℚ)*(7*Fintype.card B) at ha
    calc
      _ ≤ ∑ s : B, (2*(d v)^2 + 2*(r s)^2) := by
        apply sum_le_sum
        intro s _
        by_cases h : P (e (v,s)) = true
        · have hlo : (numSat (e (v,s)) (a s) : ℚ) < (1-ε)*m := by
            by_contra! hbad
            have := hs (e (v,s)) ⟨a s,hbad⟩
            simp [h] at this
          have hg' : g ≤ r s - d v := by
            dsimp only [g,r,d]
            linarith
          rw [show w (e (v,s)) = 1 from if_pos h,mul_one]
          have hg0 : 0 ≤ g := mul_nonneg hg.le (Nat.cast_nonneg _)
          nlinarith [sq_nonneg (r s+d v)]
        · rw [show w (e (v,s)) = 0 from if_neg h,mul_zero]
          positivity
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
        linarith
  have hw : (#{I | P I = true} : ℚ) = ∑ I, w I := (sum_boole _ _).symm
  rw [hw,← e.sum_comp w,Fintype.sum_prod_type,← Fintype.card_congr e,Fintype.card_prod]
  push_cast
  change g^2 * _ ≤ _
  simp only [mul_sum]
  refine (sum_le_sum (fun v _ => row v)).trans ?_
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  change ∑ v : V, (d v)^2 ≤ (n:ℚ) * Fintype.card V at ho
  linarith [mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg (α:=ℚ) (Fintype.card B))]

def H1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ n →
    ∀ Δ c : ℚ, 0 < Δ → (m:ℚ) ≤ Δ*n →
    (c:ℝ) < (1-Real.exp (-Δ))/Δ →
    ∃ u : ℚ, c*m ≤ u ∧
      ∑ v : Fin m → Fin 3 → Fin n, (((univ.image fun j => v j 0).card : ℚ) - u)^2 ≤
        (n:ℚ) * Fintype.card (Fin m → Fin 3 → Fin n)

def H2 : Prop :=
  ∀ (n m : ℕ) (v : Fin m → Fin 3 → Fin n),
    ∃ a : (Fin m → Fin 3 → Bool) → Fin n → Bool, ∑ s : Fin m → Fin 3 → Bool,
      (8*((m:ℚ)-numSat (fun j k => (v j k,s j k)) (a s)) -
        (m-(univ.image fun j => v j 0).card : ℚ))^2 ≤
          (m:ℚ)*(7*Fintype.card (Fin m → Fin 3 → Bool))

def H3 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε ≤ 1 / 8 → 7 / 8 < Δ → Δ ≤ 6 →
    (1-Real.exp (-(Δ:ℝ)))/Δ ≤ 1 - 8*(ε:ℝ) →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

theorem main : H1 → H2 → H3 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1.H1 := by
  intro occ sgn rest ε Δ he he' hd hd'
  by_cases h : (1-Real.exp (-(Δ:ℝ)))/Δ ≤ 1 - 8*(ε:ℝ)
  · exact rest ε Δ he he' hd hd' h
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_of_not_ge h)
  have hcq : 1 - 8*ε < c := by exact_mod_cast hc
  let g := 8*ε-1+c
  have hg : 0 < g := by dsimp [g]; linarith
  have hd0 : 0 < Δ := by linarith
  rintro ⟨f,_,hs,ht⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (700/g^2)
  obtain ⟨n,hn,hNn,hn4⟩ := (ht.and ((Filter.eventually_ge_atTop N).and
    (Filter.eventually_ge_atTop 4))).exists
  let m := ⌊Δ * n⌋.toNat
  have hnq : 4 ≤ (n:ℚ) := by exact_mod_cast hn4
  have heq : (m:ℚ) = (⌊Δ*n⌋:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ Δ*n))
  have hm : (m:ℚ) ≤ Δ*n := heq.trans_le (Int.floor_le _)
  have hl : Δ*n < (m:ℚ)+1 := by rw [heq]; exact Int.lt_floor_add_one _
  have hlo : (n:ℚ) ≤ 2*m := by nlinarith
  have hhi : (m:ℚ) ≤ 6*n := by nlinarith
  have q := bound occ sgn n m (by omega) Δ c ε hd0 hm hc' hg
    (fun I => f (encInst I)) (hs n)
  let T : ℚ := Fintype.card (Fin m → Fin 3 → Fin n × Bool)
  have tp : 0 < T := by
    dsimp [T]
    simp only [Fintype.card_pi_const,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have hn0 : 0 < n := by omega
    positivity
  have low : (g*m)^2 * (1/2*T) ≤ (2*n+14*m:ℚ)*T :=
    (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans q
  have up : (g*m)^2 * (1/2) ≤ 2*n+14*(m:ℚ) :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact low) tp
  have big : 700 < (n:ℚ)*g^2 := (div_lt_iff₀ (by positivity)).mp
    (hN.trans_le (by exact_mod_cast hNn))
  have b := mul_lt_mul_of_pos_right big (show 0 < (n:ℚ) by linarith)
  have d := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlo 2) (sq_nonneg g)
  linarith

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2
