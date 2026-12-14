import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2
import Mathlib
open Finset
namespace FirstLiteral
abbrev Idx (n m : ℕ) := Fin m → Fin 3 → Fin n
abbrev Signs (m : ℕ) := Fin m → Fin 3 → Bool

variable {n m : ℕ}

def hits (v : Idx n m) := univ.image fun j => v j 0

def miss (x : Fin n) (v : Idx n m) : ℚ := if x ∉ hits v then 1 else 0

lemma avoid (t : Finset (Fin n)) :
    #{v : Idx n m | ∀ j, v j 0 ∈ t} = (t.card * n^2)^m := by
  let c : Finset (Fin 3 → Fin n) := Fintype.piFinset
    (fun k : Fin 3 => if k = 0 then t else univ)
  have hc : c.card = t.card * n^2 := by
    simp [c, Fintype.card_piFinset, Fin.prod_univ_succ, pow_two]
  have h : (univ.filter fun v : Idx n m => ∀ j, v j 0 ∈ t) = Fintype.piFinset (fun _ : Fin m => c) := by
    ext v
    simp only [c,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h j k
      by_cases hk : k = 0 <;> simp [hk,h]
    · intro h j
      simpa using h j 0
  rw [h, Fintype.card_piFinset]
  simp [hc]

lemma single (x : Fin n) (hn : 2 ≤ n) :
    ∑ v : Idx n m, miss x v = (((n:ℚ)-1)*n^2)^m := by
  unfold miss
  rw [sum_boole]
  have e : (univ.filter fun v : Idx n m => x ∉ hits v) =
      (univ.filter fun v : Idx n m => ∀ j, v j 0 ∈ univ.erase x) := by
    ext v
    simp [hits]
  rw [e, avoid, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  rfl

lemma pair (x y : Fin n) (hne : x ≠ y) (hn : 2 ≤ n) :
    ∑ v : Idx n m, miss x v * miss y v = (((n:ℚ)-2)*n^2)^m := by
  have e : (univ.filter fun v : Idx n m => x ∉ hits v ∧ y ∉ hits v) =
      (univ.filter fun v : Idx n m => ∀ j, v j 0 ∈ (univ.erase x).erase y) := by
    ext v
    simp [hits, forall_and, and_comm]
  have f (v : Idx n m) : miss x v * miss y v =
      (if x ∉ hits v ∧ y ∉ hits v then (1:ℚ) else 0) := by
    unfold miss
    split_ifs <;> simp_all
  simp_rw [f]
  rw [sum_boole, e, avoid, card_erase_of_mem (by simp [Ne.symm hne]),
    card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.sub_sub]
  norm_num [Nat.cast_sub hn]

lemma size : (Fintype.card (Idx n m) : ℚ) = ((n:ℚ)*n^2)^m := by
  simp [Idx, show (3:ℕ) = 2+1 from rfl, pow_succ' (n:ℚ) 2]

lemma variance {ι Ω : Type} [Fintype ι] [Fintype Ω] (f : ι → Ω → ℚ) (b : ℚ)
    (diag : ∀ i, ∑ w, f i w * f i w ≤ b)
    (cross : ∀ i j, i ≠ j → ∑ w, f i w * f j w ≤ 0) :
    ∑ w, (∑ i, f i w)^2 ≤ Fintype.card ι * b := by
  classical
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ι, b := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      calc
        _ ≤ ∑ j : ι, if i = j then b else 0 := by
          apply sum_le_sum
          intro j _
          by_cases h : i = j
          · subst j
            simpa using diag i
          · simpa [h] using cross i j h
        _ = b := by simp
    _ = _ := by simp

theorem occupancy (n m : ℕ) (hn : 2 ≤ n)
    (Δ c : ℚ) (hd : 0 < Δ) (hm : (m:ℚ) ≤ Δ*n)
    (h : (c:ℝ) < (1-Real.exp (-Δ))/Δ) :
    ∃ u : ℚ, c*m ≤ u ∧
      ∑ v : Idx n m, ((hits v).card - u)^2 ≤
        (n:ℚ) * Fintype.card (Idx n m) := by
  let T : ℚ := Fintype.card (Idx n m)
  let A := (((n:ℚ)-1)*n^2)^m
  let p := A/T
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have ht : 0 < T := by
    dsimp [T]
    rw [size]
    positivity
  have e : T*p = A := mul_div_cancel₀ _ ht.ne'
  have ha : 0 ≤ A := by unfold A; exact pow_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) _
  have hp : 0 ≤ p := div_nonneg ha ht.le
  have hu : A ≤ T := by
    dsimp [A,T]
    rw [size]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) _
  have hp' : p ≤ 1 := (div_le_one ht).mpr hu
  refine ⟨n-n*p,?_,?_⟩
  · have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hd0 : 0 < (Δ:ℝ) := by exact_mod_cast hd
    have hm' : (m:ℝ) ≤ Δ*n := by exact_mod_cast hm
    have p_eq : (p:ℝ) = (-(1/(n:ℝ))+1)^m := by
      dsimp [p,A,T]
      rw [size]
      push_cast
      rw [← div_pow]
      congr 1
      field_simp
      ring
    let a := (m:ℝ)/((Δ:ℝ)*n)
    have ha0 : 0 ≤ a := by unfold a; positivity
    have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr hm'
    have hcv := convexOn_exp.2 (Set.mem_univ (-(Δ:ℝ))) (Set.mem_univ 0)
      ha0 (sub_nonneg.mpr ha1) (show a+(1-a)=1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hcv
    have hexp : (p:ℝ) ≤ Real.exp (a * -(Δ:ℝ)) := by
      rw [p_eq,show a * -(Δ:ℝ) = (m:ℝ) * -(1/(n:ℝ)) by unfold a; field_simp, Real.exp_nat_mul]
      apply pow_le_pow_left₀ _ (Real.add_one_le_exp _)
      have := (div_le_one hn0).mpr (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    have hlo := mul_le_mul_of_nonneg_left (hexp.trans hcv) hn0.le
    have eq : (n:ℝ)*(a*Real.exp (-Δ)+(1-a)) =
        n - ((1-Real.exp (-Δ))/Δ)*m := by
      unfold a
      field_simp
      ring
    rw [eq] at hlo
    have hh := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) m)
    have := show (c:ℝ)*m ≤ n-(n:ℝ)*p by linarith
    exact_mod_cast this
  let f := fun (x : Fin n) (v : Idx n m) => miss x v - p
  have hf (v : Idx n m) : ((hits v).card - (n-n*p))^2 = (∑ x, f x v)^2 := by
    have h : (∑ x, miss x v) = (n:ℚ) - (hits v).card := by
      unfold miss
      rw [sum_boole, show (univ.filter fun x => x ∉ hits v) = (hits v)ᶜ by ext; simp,
        card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_fin]
    simp only [f,sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp_rw [hf]
  refine (variance f T ?_ ?_).trans (by rw [Fintype.card_fin])
  · intro x
    have a (v : Idx n m) : f x v * f x v = miss x v*(1-2*p) + p^2 := by
      simp only [f,miss]
      split <;> ring
    simp_rw [a]
    rw [sum_add_distrib,← sum_mul,single x hn,sum_const,card_univ,nsmul_eq_mul]
    change A*(1-2*p) + T*p^2 ≤ T
    rw [← e]
    nlinarith [mul_le_mul_of_nonneg_left hp' ht.le,mul_nonneg ht.le (sq_nonneg p)]
  · intro x y hxy
    have h : (((n:ℚ)-2)*n^2)^m ≤ T*p^2 := by
      apply le_of_mul_le_mul_left _ ht
      rw [show T*(T*p^2) = A^2 by rw [← e]; ring]
      dsimp [T,A]
      rw [size, ← mul_pow, ← pow_mul, mul_comm m, pow_mul]
      apply pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _)))
      nlinarith [sq_nonneg ((n:ℚ)^2)]
    have a (v : Idx n m) : f x v * f y v =
        miss x v * miss y v - (miss x v + miss y v)*p + p^2 := by
      dsimp [f]
      ring
    simp_rw [a]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_add_distrib,pair x y hxy hn,
      single x hn,single y hn,sum_const,card_univ,nsmul_eq_mul]
    change _ - (A+A)*p + T*p^2 ≤ 0
    rw [← e]
    linarith

end FirstLiteral

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2.H1 := FirstLiteral.occupancy
