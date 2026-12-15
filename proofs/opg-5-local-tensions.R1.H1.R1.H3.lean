import OMAReductions.R_opg_5_local_tensions_R1_H1_R1

import Mathlib
/-! An integral lift for any finite directed incidence model. -/
namespace FiveLift
open Finset
variable {V E : Type} [Fintype E] [DecidableEq V]

def D (s t : E → V) (w : E → ℤ) (v : V) :=
  ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))

def Legal (s t : E → V) (w z : E → ℤ) :=
  (∀ e, 0 < |z e| ∧ |z e| < 5 ∧ z e ≡ w e [ZMOD 5]) ∧ (∀ v, 5 ∣ D s t z v)

def UnitAt (x v : V) : ℤ := if x = v then 5 else 0

def Good (s t : E → V) (w z : E → ℤ) (x : V) (A : Finset V) :=
  ∀ y ∈ A, ∃ f : E → ℤ, Legal s t w f ∧
    (∀ v, D s t f v = D s t z v - UnitAt x v + UnitAt y v) ∧
    ∀ e, f e ≠ z e → s e ∈ A ∧ t e ∈ A
variable {s t : E → V} {w z : E → ℤ}

private theorem change_one (f : E → ℤ) (hf : Legal s t w f)
    (a b : V) (e : E)
    (edge : (s e = a ∧ t e = b ∧ 0 < f e) ∨ (t e = a ∧ s e = b ∧ f e < 0)) :
    ∃ g : E → ℤ, Legal s t w g ∧
      (∀ v, D s t g v = D s t f v - UnitAt a v + UnitAt b v) ∧
      (∀ i, i ≠ e → g i = f i) := by
  classical
  let g := fun i => if i = e then (if 0 < f e then f e - 5 else f e + 5) else f i
  have rest (i : E) (hi : i ≠ e) : g i = f i := by simp [g,hi]
  have net (v : V) : D s t g v = D s t f v - UnitAt a v + UnitAt b v := by
    have h : D s t g v - D s t f v = -UnitAt a v + UnitAt b v := by
      unfold D
      rw [← sum_sub_distrib,sum_eq_single e]
      · rcases edge with ⟨es,et,ep⟩|⟨et,es,en⟩
        · simp only [g,if_pos rfl,if_pos ep,es,et,UnitAt]
          split_ifs <;> omega
        · simp only [g,if_pos rfl,if_neg (not_lt_of_ge en.le),es,et,UnitAt]
          split_ifs <;> omega
      · intro i _ hi
        rw [rest i hi,sub_self]
      · simp
    omega
  refine ⟨g,⟨?_,?_⟩,net,rest⟩
  · intro i
    by_cases he : i=e
    · subst i
      obtain ⟨hn,hl,hr⟩ := hf.1 e
      rw [Int.modEq_iff_dvd] at hr
      rw [abs_lt] at hl
      rw [abs_pos] at hn
      simp only [g,if_pos rfl,Int.modEq_iff_dvd,abs_lt,abs_pos]
      split <;> omega
    · rw [rest i he]
      exact hf.1 i
  · intro v
    have := hf.2 v
    rw [net]
    unfold UnitAt
    split_ifs <;> omega

private theorem extend {x a b : V} {A : Finset V}
    (good : Good s t w z x A) (ha : a ∈ A) (hb : b ∉ A) (e : E)
    (edge : (s e = a ∧ t e = b ∧ 0 < z e) ∨ (t e = a ∧ s e = b ∧ z e < 0)) :
    Good s t w z x (insert b A) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · obtain ⟨f,hf,net,hsub⟩ := good a ha
    have he : f e = z e := by
      by_contra no
      obtain ⟨h1,h2⟩ := hsub e no
      rcases edge with ⟨_,eq,_⟩|⟨_,eq,_⟩ <;> exact hb (eq ▸ (by assumption))
    obtain ⟨g,hg,net',rest⟩ := change_one f hf a y e (by rw [he];exact edge)
    refine ⟨g,hg,fun v => by rw [net',net];omega,?_⟩
    intro i hi
    by_cases h : i=e
    · subst i
      rcases edge with ⟨hs,ht,_⟩|⟨ht,hs,_⟩ <;> simp [hs,ht,ha]
    · rw [rest i h] at hi
      have := hsub i hi
      exact ⟨mem_insert_of_mem this.1,mem_insert_of_mem this.2⟩
  · obtain ⟨f,hf,net,hsub⟩ := good y hy
    exact ⟨f,hf,net,fun i hi =>
      ⟨mem_insert_of_mem (hsub i hi).1,mem_insert_of_mem (hsub i hi).2⟩⟩
theorem cut (s t : E → V) (z : E → ℤ) (A : Finset V) :
    ∑ v ∈ A, D s t z v = ∑ e, ((if s e ∈ A then z e else 0) -
        (if t e ∈ A then z e else 0)) := by
  unfold D
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]

variable [Fintype V]

theorem reachable {x : V} (hz : Legal s t w z) (hx : 0 < D s t z x) :
    ∃ (y : V) (g : E → ℤ), D s t z y < 0 ∧ Legal s t w g ∧
      ∀ v, D s t g v = D s t z v - UnitAt x v + UnitAt y v := by
  classical
  let sets := univ.filter (fun A : Finset V => x ∈ A ∧ Good s t w z x A)
  have seed : Good s t w z x {x} := by
    intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨z,hz,fun v => by omega,fun _ h => (h rfl).elim⟩
  have ne : sets.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,seed⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image sets Finset.card ne
  obtain ⟨xa,hgood⟩ := (mem_filter.mp hA).2
  have closed (a b : V) (ha : a ∈ A) (e : E)
      (edge : (s e = a ∧ t e = b ∧ 0 < z e) ∨ (t e = a ∧ s e = b ∧ z e < 0)) :
      b ∈ A := by
    by_contra hb
    have := hmax (insert b A) (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem xa,
      extend hgood ha hb e edge⟩)
    rw [card_insert_of_notMem hb] at this
    omega
  have total : ∑ v ∈ A, D s t z v ≤ 0 := by
    rw [cut]
    apply sum_nonpos
    intro e _
    by_cases hs : s e ∈ A
    · have h : 0 < z e → t e ∈ A := fun p => closed _ _ hs e (.inl ⟨rfl,rfl,p⟩)
      simp only [if_pos hs]
      split
      · simp
      · rename_i ht; exact sub_nonpos.mpr (le_of_not_gt (fun hz => ht (h hz)))
    · simp only [if_neg hs]
      split
      · rename_i ht
        have h : ¬z e < 0 := fun p => hs (closed _ _ ht e (.inr ⟨rfl,rfl,p⟩))
        omega
      · simp
  have hn : ∃ y ∈ A, D s t z y < 0 := by
    by_contra! h
    exact (not_lt_of_ge total) (sum_pos' h ⟨x,xa,hx⟩)
  obtain ⟨y,hy,neg⟩ := hn
  obtain ⟨g,hg,e,_⟩ := hgood y hy
  exact ⟨y,g,neg,hg,e⟩
theorem lift {s t : E → V} (w : E → ℤ)
    (hw : ∀ e, 0 < |w e| ∧ |w e| < 5) (div : ∀ v, 5 ∣ D s t w v) :
    ∃ z : E → ℤ, (∀ e, 0 < |z e| ∧ |z e| < 5 ∧ z e ≡ w e [ZMOD 5]) ∧
      ∀ v, D s t z v = 0 := by
  classical
  let cost := fun z : E → ℤ => ∑ v, (D s t z v).toNat
  have ex : ∃ k : ℕ, ∃ z, Legal s t w z ∧ cost z = k :=
    ⟨_,w,⟨fun e => ⟨(hw e).1,(hw e).2,Int.ModEq.refl _⟩,div⟩,rfl⟩
  obtain ⟨z,hz,hmin⟩ := Nat.find_spec ex
  have nonpos (x : V) : D s t z x ≤ 0 := by
    by_contra! h
    obtain ⟨y,g,neg,hg,update⟩ := reachable hz h
    have ne : x ≠ y := by intro e; subst y;omega
    have smaller : cost g < cost z := by
      have hy := hz.2 y
      apply sum_lt_sum
      · intro v _
        rw [update]
        unfold UnitAt
        by_cases ey : y=v
        · subst v; simp [ne]; omega
        · rw [if_neg ey]
          split <;> omega
      · refine ⟨x,mem_univ _,?_⟩
        rw [update]
        rw [show UnitAt x x = 5 by simp [UnitAt], show UnitAt y x = 0 by simp [UnitAt,ne.symm]]
        omega
    exact (not_lt_of_ge (Nat.find_min' ex (m := cost g) ⟨g,hg,rfl⟩))
      (smaller.trans_eq hmin)
  have total : ∑ v, D s t z v = 0 := by rw [cut];simp
  refine ⟨z,hz.1,fun v => ?_⟩
  by_contra h
  have ht := sum_neg' (s := univ) (f := D s t z) (fun v _ => nonpos v)
    ⟨v,mem_univ _,lt_of_le_of_ne (nonpos v) h⟩
  exact ht.ne total

theorem finite_lift : ∀ (m : ℕ) (E : Type) [Fintype E] (s t : E → Fin m),
    let net := fun (w : E → ℤ) (v : Fin m) =>
      ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))
    ∀ w : E → ℤ, (∀ e, 0 < |w e| ∧ |w e| < 5) → (∀ v, 5 ∣ net w v) →
    ∃ z : E → ℤ, (∀ e, 0 < |z e| ∧ |z e| < 5 ∧ z e ≡ w e [ZMOD 5]) ∧
      ∀ v, net z v = 0 := by
  intro m E inst s t net w hw h
  exact lift (s:=s) (t:=t) w hw h
end FiveLift

theorem OMA.solution : OMA.R_opg_5_local_tensions_R1_H1_R1.H3 := FiveLift.finite_lift
