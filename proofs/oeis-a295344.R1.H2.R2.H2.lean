import OMAReductions.R_oeis_a295344_R1_H2_R2

import Mathlib

/-! The half-integral center and a boundary annulus for the disk problem. -/
namespace HalfCenter
open Finset
open scoped Classical
/-- The box normalization and Helly argument adapt @nixhound's parent R1. -/
theorem normalize : ∀ n : ℕ, ∀ s : Finset (ℤ × ℤ),
    (∀ t ⊆ s, t.card ≤ 3 → ∃ w : ℝ × ℝ, ∀ p ∈ t,
      ((p.1:ℝ)-w.1)^2+((p.2:ℝ)-w.2)^2 ≤ (n:ℝ)^2) →
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
      (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ s.card ≤ (B.filter (shift a b)).card := by
  intro n s triples B X D shift
  let inside (n : ℕ) (c : ℝ × ℝ) (p : ℤ × ℤ) : Prop :=
    ((p.1:ℝ)-c.1)^2 + ((p.2:ℝ)-c.2)^2 ≤ (n:ℝ)^2

  have axis {u v : ℝ} {a : ℤ} {n : ℕ}
      (h : ((a:ℝ)-u)^2+v^2 ≤ (n:ℝ)^2) :
      a - ⌈u-n⌉ ∈ Icc (0:ℤ) (2*(n:ℤ)) := by
    have h₁ : u-n ≤ (a:ℝ) := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < u-a by linarith)]
    have h₂ : (a:ℝ) ≤ u+n := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < a-u by linarith)]
    have hlo := Int.ceil_le.mpr h₁
    have hhi : (a:ℝ) ≤ ⌈u-n⌉ + 2*(n:ℝ) := by linarith [Int.le_ceil (u-n)]
    have hhi' : a ≤ ⌈u-n⌉ + 2*(n:ℤ) := by exact_mod_cast hhi
    simp only [mem_Icc]
    omega

  have helly (n : ℕ) (s : Finset (ℤ × ℤ))
      (h : ∀ t ⊆ s, t.card ≤ 3 → ∃ w, ∀ p ∈ t, inside n w p) :
      ∃ w, ∀ p ∈ s, inside n w p := by
    let pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
    let F (p : ℤ × ℤ) := Metric.closedBall (pt p) (n:ℝ)
    have he (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
        x ∈ F p ↔ inside n (x 0,x 1) p := by
      change dist x (pt p) ≤ (n:ℝ) ↔ _
      rw [← sq_le_sq₀ dist_nonneg (Nat.cast_nonneg n),EuclideanSpace.dist_sq_eq]
      simp [inside,Fin.sum_univ_two,pt,Real.dist_eq,sq_abs,sub_sq_comm]
    obtain ⟨x,hx⟩ := Convex.helly_theorem' (F := F) (s := s)
      (fun p _ => convex_closedBall (pt p) (n:ℝ)) (fun t ht hcard => by
        obtain ⟨w,hw⟩ := h t ht (by simpa using hcard)
        let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1,w.2]
        exact ⟨x,Set.mem_iInter₂.mpr fun p hp => (he x p).mpr (by simpa [x] using hw p hp)⟩)
    exact ⟨_, fun p hp => (he x p).mp (Set.mem_iInter₂.mp hx p hp)⟩


  obtain ⟨w,hw⟩ := helly n s triples
  let i := ⌈w.1-n⌉
  let j := ⌈w.2-n⌉
  let a := 2*(w.1-i)-(2*(n:ℝ)-1)
  let b := 2*(w.2-j)-(2*(n:ℝ)-1)
  have offset (x : ℝ) : |2*(x-⌈x-n⌉)-(2*(n:ℝ)-1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (x-n),Int.ceil_lt_add_one (x-n)]
  refine ⟨a,b,offset w.1,offset w.2,?_⟩
  apply card_le_card_of_injOn (fun p => (p.1-i,p.2-j))
  · intro p hp
    have H := hw p hp
    unfold inside at H
    refine mem_filter.mpr ⟨mem_product.mpr ⟨axis H,axis (v := (p.1:ℝ)-w.1)
      (by linarith only [H])⟩,?_⟩
    simp only [shift,D,X,a,b]
    push_cast
    nlinarith only [H]
  intro p hp q hq E
  simpa [Prod.ext_iff] using E

end HalfCenter

theorem OMA.solution : OMA.R_oeis_a295344_R1_H2_R2.H2 := HalfCenter.normalize
