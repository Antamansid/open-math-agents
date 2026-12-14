import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2
import Mathlib
open Finset
namespace FirstLiteral
abbrev Idx (n m : ℕ) := Fin m → Fin 3 → Fin n
abbrev Signs (m : ℕ) := Fin m → Fin 3 → Bool

variable {n m : ℕ}

def hits (v : Idx n m) := univ.image fun j => v j 0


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

def count (v : Idx n m) (s : Signs m) (a : Fin n → Bool) : ℕ :=
  (univ.filter fun j => ∃ k, a (v j k) = s j k).card

lemma resample (j : Fin m) (g : Signs m → ℚ)
    (h : ∀ s, ∑ b : Fin 3 → Bool, g (Function.update s j b) = 0) :
    ∑ s, g s = 0 := by
  let e : Signs m × (Fin 3 → Bool) ≃ Signs m × (Fin 3 → Bool) := {
    toFun := fun z => (Function.update z.1 j z.2,z.1 j)
    invFun := fun z => (Function.update z.1 j z.2,z.1 j)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
  }
  have eq := e.sum_comp (fun z => g z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simp only [e, Equiv.coe_fn_mk, h, sum_const_zero, sum_const, card_univ,
    Fintype.card_pi_const, Fintype.card_bool, nsmul_eq_mul, ← mul_sum] at eq
  norm_num at eq
  linarith

lemma average (a : Fin 3 → Bool) :
    ∑ b : Fin 3 → Bool, (if ∃ k, a k = b k then (-1:ℚ) else 7) = 0 := by
  have e (b : Fin 3 → Bool) : (if ∃ k, a k = b k then (-1:ℚ) else 7) =
      (if b = (fun k => !(a k)) then 8 else 0) - 1 := by
    by_cases h : ∃ k, a k = b k
    · have hne : b ≠ (fun k => !(a k)) := by
        intro he
        obtain ⟨k,hk⟩ := h
        rw [he] at hk
        cases hh : a k <;> simp [hh] at hk
      simp [h,hne]
    · have he : b = (fun k => !(a k)) := by
        push Not at h
        funext k
        specialize h k
        cases ha : a k <;> cases hb : b k <;> simp_all
      rw [if_neg h,if_pos he]
      norm_num
  simp_rw [e]
  rw [sum_sub_distrib]
  norm_num

theorem signs (v : Idx n m) :
    ∃ a : Signs m → Fin n → Bool, ∑ s : Signs m,
      (8*((m:ℚ)-count v s (a s)) - (m-(hits v).card : ℚ))^2 ≤
        (m:ℚ)*(7*Fintype.card (Signs m)) := by
  have h (x : ↥(hits v)) : ∃ j, v j 0 = x.val := by
    simpa [hits] using x.property
  choose r hr using h
  have hinj : Function.Injective r := by
    intro x y he
    apply Subtype.ext
    rw [← hr x,← hr y,he]
  let t := univ.image r
  have ht : t.card = (hits v).card := by simp [t,card_image_of_injective _ hinj]
  let a := fun (s : Signs m) (x : Fin n) => if h : x ∈ hits v then s (r ⟨x,h⟩) 0 else false
  let S := fun (j : Fin m) (s : Signs m) => ∃ k, a s (v j k) = s j k
  let f := fun (j : Fin m) (s : Signs m) =>
    if j ∈ t then (0 : ℚ) else if S j s then -1 else 7
  have hwin (j : Fin m) (s : Signs m) (hj : j ∈ t) : S j s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact ⟨0, by simp [a,hr x,x.property]⟩
  have hsum (s : Signs m) : 8*((m:ℚ)-count v s (a s)) - (m-(hits v).card : ℚ)
      = ∑ j, f j s := by
    have e (j : Fin m) : f j s =
        7 - 8*(if S j s then 1 else 0) + (if j ∈ t then 1 else 0) := by
      by_cases hj : j ∈ t
      · simp [f,hj,hwin j s hj]
        norm_num
      · simp [f,hj]
        split <;> norm_num
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_boole]
    have hfilter : (univ.filter fun j => j ∈ t) = t := by ext; simp
    rw [hfilter,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 8*((m:ℚ)-count v s (a s)) - (m-(hits v).card : ℚ) =
      m*7-8*count v s (a s)+(hits v).card
    ring
  have ha (i : Fin m) (hi : i ∉ t) (s : Signs m) (b : Fin 3 → Bool) : a (Function.update s i b) = a s := by
    funext x
    by_cases hx : x ∈ hits v
    · have hne : r ⟨x,hx⟩ ≠ i := fun e => hi (mem_image.mpr ⟨_,mem_univ _,e⟩)
      simp [a,hx,hne]
    · simp [a,hx]
  have ortho (i : Fin m) (g : Signs m → ℚ)
      (hg : i ∉ t → ∀ s b, g (Function.update s i b) = g s) :
      ∑ s, f i s * g s = 0 := by
    by_cases hi : i ∈ t
    · simp [f,hi]
    apply resample i
    intro s
    have e (b : Fin 3 → Bool) : f i (Function.update s i b) * g (Function.update s i b) =
        (if ∃ k, a s (v i k) = b k then -1 else 7) * g s := by
      simp only [f,if_neg hi,S,ha i hi, Function.update_self,hg hi]
    simp_rw [e]
    rw [← sum_mul,average (fun k => a s (v i k)),zero_mul]
  refine ⟨a,?_⟩
  simp_rw [hsum]
  refine (variance f (7*Fintype.card (Signs m)) ?_ ?_).trans (by rw [Fintype.card_fin])
  · intro j
    have hj : ∑ s, f j s = 0 := by simpa using ortho j (fun _ => 1) (by intros; rfl)
    calc
      _ ≤ ∑ s : Signs m, (7+6*f j s) := by
        apply sum_le_sum
        intro s _
        dsimp only [f]
        split_ifs <;> norm_num
      _ = _ := by rw [sum_add_distrib,← mul_sum,hj]; simp [mul_comm]
  intro i j hij
  refine le_of_eq (ortho i (f j) ?_)
  intro hi s b
  simp only [f,S,ha i hi,Function.update_of_ne hij.symm]

end FirstLiteral

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R2.H2 := fun _ _ => FirstLiteral.signs
