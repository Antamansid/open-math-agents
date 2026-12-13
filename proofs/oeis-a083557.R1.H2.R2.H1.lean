import OMAReductions.R_oeis_a083557_R1_H2_R2
import Mathlib
/-! Product control for distinct odd inputs of d_i x_(i+1)=3x_i+2.
The argument only uses separation by two, not primality. -/
namespace OddTrace
open Finset

theorem envelope (b : ℕ) (hb : 3 ≤ b) (s : Finset ℕ)
    (good : ∀ x ∈ s, b ≤ x ∧ Odd x) :
    (b-1)*(∏ x ∈ s, (x+1)) ≤ (b-1+2*s.card)*∏ x ∈ s, (x-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s gt ih =>
    have hx := good x (mem_insert_self _ _)
    have rest (y : ℕ) (hy : y ∈ s) := good y (mem_insert_of_mem hy)
    have inj : Set.InjOn (fun y : ℕ => (y-b)/2) ↑s := by
      intro i hi j hj eq
      change (i-b)/2=(j-b)/2 at eq
      obtain ⟨il,it⟩ := rest i hi
      obtain ⟨jl,jt⟩ := rest j hj
      have := Nat.odd_iff.mp it
      have := Nat.odd_iff.mp jt
      omega
    have size : s.card ≤ (x-b)/2 := by
      rw [← card_image_of_injOn inj]
      refine le_trans (card_le_card (t := range ((x-b)/2)) ?_) (card_range _).le
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨l,o⟩ := rest y hy
      have := Nat.odd_iff.mp hx.2
      have := Nat.odd_iff.mp o
      have := gt y hy
      exact mem_range.mpr (by omega)
    have r : (x+1)*(b-1+2*s.card) ≤ (b-1+2*(s.card+1))*(x-1) := by
      have e : x+1=(x-1)+2 := by omega
      rw [e]
      nlinarith [show b-1+2*s.card ≤ x-1 by omega]
    have ne : x ∉ s := fun h => (gt x h).false
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne,mul_left_comm]
    refine le_trans (Nat.mul_le_mul_left (x+1) (ih rest)) ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ r

theorem local_bound (x : ℕ) (h : 3 ≤ x) :
    (3*x+2)^3 * (x-1) ≤ (3*x)^3*(x+1) := by
  have e : x=(x-1)+1 := by omega
  zify [show 1 ≤ x by omega]
  nlinarith [sq_nonneg (x:ℤ)]

theorem estimate (x d : ℕ → ℕ) (b : ℕ) (hb : 3 ≤ b)
    (good : ∀ i, b ≤ x i ∧ Odd (x i)) (rel : ∀ i, d i * x (i+1) = 3*x i+2)
    (N : ℕ) (inj : Set.InjOn x ↑(range N)) :
    ((∏ i ∈ range N, d i)*x N)^3*(b-1) ≤
      (3^N*x 0)^3*(b-1+2*N) := by
  have env := envelope b hb ((range N).image x) (by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact good j)
  rw [card_image_of_injOn inj,card_range,prod_image inj,prod_image inj] at env
  have shift : (∏ i ∈ range N, x (i+1))*x 0 = (∏ i ∈ range N, x i)*x N := by
    exact (prod_range_succ' x N).symm.trans (prod_range_succ x N)
  have terms :
      (∏ i ∈ range N, (d i*x (i+1))^3*(x i-1)) ≤
      ∏ i ∈ range N, (3*x i)^3*(x i+1) := by
    apply prod_le_prod'
    intro i _
    rw [rel]
    exact local_bound _ (hb.trans (good i).1)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,prod_mul_distrib,
    prod_mul_distrib,prod_const,card_range] at terms
  let X := ∏ i ∈ range N, x i
  let Y := ∏ i ∈ range N, x (i+1)
  let A := ∏ i ∈ range N, (x i-1)
  let B := ∏ i ∈ range N, (x i+1)
  let D := ∏ i ∈ range N, d i
  change Y*x 0 = X*x N at shift
  change (D*Y)^3*A ≤ (3^N*X)^3*B at terms
  change (b-1)*B ≤ (b-1+2*N)*A at env
  have px : 0 < X := prod_pos (fun i _ => by have := (good i).1; omega)
  have pa : 0 < A := prod_pos (fun i _ => by have := (good i).1; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0<X^3*A by positivity)
  change (D*x N)^3*(b-1)*(X^3*A) ≤ (3^N*x 0)^3*(b-1+2*N)*(X^3*A)
  calc
    _ = D^3*(X*x N)^3*(b-1)*A := by ring
    _ = (D*Y)^3*A*((x 0)^3*(b-1)) := by rw [← shift]; ring
    _ ≤ (3^N*X)^3*B*((x 0)^3*(b-1)) := Nat.mul_le_mul_right _ terms
    _ = (3^N*X)^3*(x 0)^3*((b-1)*B) := by ring
    _ ≤ (3^N*X)^3*(x 0)^3*((b-1+2*N)*A) := Nat.mul_le_mul_left _ env
    _ = _ := by ring

theorem sparse (x d : ℕ → ℕ) (b : ℕ) (hb : 3 ≤ b)
    (good : ∀ i, b ≤ x i ∧ Odd (x i)) (rel : ∀ i, d i * x (i+1) = 3*x i+2)
    (N : ℕ) (inj : Set.InjOn x ↑(range N)) :
    ((range N).filter (fun j => 3^j ≤ ∏ i ∈ range j, d i)).card^3 * (b-1) ≤
      (x 0)^3*(b-1+2*N) := by
  let S := (range N).filter (fun j => 3^j ≤ ∏ i ∈ range j, d i)
  by_cases live : S.Nonempty
  · obtain ⟨j,hj,big⟩ := S.exists_max_image x live
    obtain ⟨l,h⟩ := mem_filter.mp hj
    have jN := mem_range.mp l
    have injS : Set.InjOn x ↑S := inj.mono (by intro i hi; exact (mem_filter.mp hi).1)
    have size : S.card ≤ x j := by
      have m : Set.MapsTo x ↑S ↑(Icc 1 (x j)) := by
        intro i hi
        exact mem_Icc.mpr ⟨by have := (good i).1; omega,big i hi⟩
      exact (card_le_card_of_injOn x m injS).trans (by rw [Nat.card_Icc]; omega)
    have v := estimate x d b hb good rel j
      (inj.mono (by intro i hi; exact range_mono jN.le hi))
    have r := Nat.mul_le_mul_right (b-1) (Nat.pow_le_pow_left (Nat.mul_le_mul h size) 3)
    have z := r.trans v
    rw [mul_pow,mul_pow, mul_assoc,mul_assoc ((3^j)^3)] at z
    have u := Nat.le_of_mul_le_mul_left z (by positivity)
    exact u.trans (Nat.mul_le_mul_left _ (by omega))
  · change S.card^3*(b-1) ≤ _
    rw [not_nonempty_iff_eq_empty.mp live]
    simp

theorem short (x d : ℕ → ℕ) (b : ℕ) (hb : 3 ≤ b)
    (good : ∀ i, b ≤ x i ∧ Odd (x i)) (rel : ∀ i, d i * x (i+1) = 3*x i+2)
    (N : ℕ) (inj : Set.InjOn x ↑(range N)) (pos : 0 < N) (ret : x N = x 0) :
    3*(b-1) ≤ N*3^N := by
  have gt : 3^N < ∏ i ∈ range N, d i := by
    have h : (∏ i ∈ range N, 3*x i) < ∏ i ∈ range N, d i*x (i+1) := by
      refine prod_lt_prod (fun i _ => by have := (good i).1; omega)
        (fun i _ => by rw [rel]; omega) ⟨0,mem_range.mpr pos,by rw [rel]; omega⟩
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range] at h
    have s := prod_range_succ' x N
    rw [prod_range_succ,ret] at s
    have v := Nat.eq_of_mul_eq_mul_right (by have := (good 0).1; omega) s
    rw [v] at h
    exact lt_of_mul_lt_mul_right h (Nat.zero_le _)
  have parity (s : Finset ℕ) : Odd (∏ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have u : Odd (d i * x (i+1)) := by
        rw [rel]
        exact ((by decide : Odd (3:ℕ)).mul (good i).2).add_even (by decide)
      rw [prod_insert hi]
      exact (Nat.odd_mul.mp u).1.mul ih
  have bound : 3^N + 2 ≤ ∏ i ∈ range N, d i := by
    have := Nat.odd_iff.mp (parity (range N))
    have := Nat.odd_iff.mp (show Odd ((3:ℕ)^N) from (by decide : Odd (3:ℕ)).pow)
    omega
  have v := estimate x d b hb good rel N inj
  rw [ret,mul_pow,mul_pow,mul_right_comm,mul_right_comm ((3^N)^3)] at v
  have px : 0 < x 0 := by have := (good 0).1; omega
  have w := Nat.le_of_mul_le_mul_right v (by positivity)
  have lower : (3^N)^3 + 6*(3^N)^2 ≤ (∏ i ∈ range N, d i)^3 :=
    le_trans (by nlinarith only [Nat.zero_le (3^N)]) (Nat.pow_le_pow_left bound 3)
  have upper := (Nat.mul_le_mul_right (b-1) lower).trans w
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*(3^N)^2 by positivity)
  nlinarith [upper]

end OddTrace

theorem OMA.solution : OMA.R_oeis_a083557_R1_H2_R2.H1 := by
  intro x d b hb good rel N inj
  exact ⟨OddTrace.sparse x d b hb good rel N inj,OddTrace.short x d b hb good rel N inj⟩

