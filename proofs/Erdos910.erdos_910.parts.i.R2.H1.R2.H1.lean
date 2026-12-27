import OMAReductions.R_Erdos910_erdos_910_parts_i_R2_H1_R2
import Mathlib
/-! Remove a single fibre of a Cantor-valued map on the puncture. -/
open Set Cardinal

namespace Puncture

variable {E : Type} [TopologicalSpace E] {X : Set E} {p : E}

private lemma deleted_connected (con : IsConnected X) (hp : p ∈ X)
    (f : E → ℕ → Bool) (hf : ContinuousOn f (X \ {p})) (z : ℕ → Bool) :
    IsConnected {x ∈ X | x = p ∨ f x ≠ z} := by
  let A := {x ∈ X | x = p ∨ f x ≠ z}
  have apex : p ∈ A := ⟨hp,Or.inl rfl⟩
  have bridge (u v : Set E) (ou : IsOpen u) (ov : IsOpen v) (cover : A ⊆ u ∪ v)
      (pu : p ∈ u) (right : (A ∩ v).Nonempty) : (A ∩ (u ∩ v)).Nonempty := by
    by_cases pv : p ∈ v
    · exact ⟨p,apex,pu,pv⟩
    obtain ⟨x,⟨xx,hx⟩,xv⟩ := right
    have xp : x ≠ p := fun e => pv (e ▸ xv)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx.resolve_left xp)
    let g : E → Bool := fun y => f y i
    have cg : ContinuousOn g (X \ {p}) :=
      (continuous_apply i).comp_continuousOn hf
    let B : Set Bool := {z i}
    obtain ⟨s,os,es⟩ := continuousOn_iff'.mp cg B (isOpen_discrete _)
    obtain ⟨t,ot,et⟩ := continuousOn_iff'.mp cg Bᶜ (isOpen_discrete _)
    have sides {y : E} (hy : y ∈ X) (ne : y ≠ p) :
        (y ∈ s ↔ f y i = z i) ∧ (y ∈ t ↔ f y i ≠ z i) := by
      have d : y ∈ X \ {p} := ⟨hy,ne⟩
      exact ⟨⟨fun h => (show y ∈ g ⁻¹' B ∩ (X \ {p}) from es.symm ▸ ⟨h,d⟩).1,
        fun h => (show y ∈ s ∩ (X \ {p}) from es ▸ ⟨h,d⟩).1⟩,
        ⟨fun h => (show y ∈ g ⁻¹' Bᶜ ∩ (X \ {p}) from et.symm ▸ ⟨h,d⟩).1,
        fun h => (show y ∈ t ∩ (X \ {p}) from et ▸ ⟨h,d⟩).1⟩⟩
    have cov : X ⊆ (u ∪ s) ∪ (v ∩ t) := by
      intro y hy
      by_cases yp : y = p
      · exact Or.inl (Or.inl (yp.symm ▸ pu))
      by_cases eq : f y i = z i
      · exact Or.inl (Or.inr ((sides hy yp).1.mpr eq))
      have ya : y ∈ A := ⟨hy,Or.inr (fun e => eq (congrFun e i))⟩
      exact (cover ya).elim (fun h => Or.inl (Or.inl h))
        (fun h => Or.inr ⟨h,(sides hy yp).2.mpr eq⟩)
    obtain ⟨y,hy,ys,yv,yt⟩ := con.isPreconnected _ _ (ou.union os) (ov.inter ot) cov
      ⟨p,hp,Or.inl pu⟩ ⟨x,xx,xv,(sides xx xp).2.mpr hi⟩
    have yp : y ≠ p := fun e => pv (e ▸ yv)
    have ne := (sides hy yp).2.mp yt
    exact ⟨y,⟨hy,Or.inr (fun e => ne (congrFun e i))⟩,
      ys.resolve_right (fun h => ne ((sides hy yp).1.mp h)),yv⟩
  refine ⟨⟨p,apex⟩,?_⟩
  intro u v ou ov cover left right
  rcases cover apex with pu|pv
  · exact bridge u v ou ov cover pu right
  · obtain ⟨x,hx,xv,xu⟩ := bridge v u ov ou (by rwa [union_comm]) pv left
    exact ⟨x,hx,xu,xv⟩

end Puncture

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/307748
-- Credit: @scsa007316, adapted large-frontier argument from Erdos910.erdos_910.parts.i.R2.H1.R1.H1
private lemma many_sets {n : ℕ} {X A : Set (EuclideanSpace ℝ (Fin n))}
    (hAX : A ⊆ X) (hAconn : IsConnected A) (hAnt : A.Nontrivial)
    (hcard : continuum ≤ Cardinal.mk ↥((X ∩ closure A) \ A)) :
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  by_contra hno
  push Not at hno
  let B : Set (EuclideanSpace ℝ (Fin n)) := (X ∩ closure A) \ A
  let Y : Set B → Set (EuclideanSpace ℝ (Fin n)) := fun S => A ∪ Subtype.val '' S
  have hYX : ∀ S : Set B, Y S ⊆ X := by
    intro S
    refine union_subset hAX ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.1
  have hYconn : ∀ S : Set B, IsConnected (Y S) := by
    intro S
    refine ⟨hAconn.nonempty.mono subset_union_left,
      hAconn.isPreconnected.subset_closure subset_union_left ?_⟩
    refine union_subset subset_closure ?_
    rintro _ ⟨b, _, rfl⟩
    exact b.2.1.2
  have hYnt : ∀ S : Set B, (Y S).Nontrivial := fun S => hAnt.mono subset_union_left
  let e : ∀ S : Set B, ↥X ≃ₜ ↥(Y S) :=
    fun S => (Classical.choice (hno (Y S) (hYX S) (hYconn S) (hYnt S))).symm
  let f : Set B → C(↥X, EuclideanSpace ℝ (Fin n)) :=
    fun S => ⟨fun x => (e S x : EuclideanSpace ℝ (Fin n)),
      continuous_subtype_val.comp (e S).continuous⟩
  have hrange : ∀ S : Set B, range (f S) = Y S := by
    intro S
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e S y).2
    · intro hx
      refine ⟨(e S).symm ⟨x, hx⟩, ?_⟩
      simp [f]
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    have hYeq : Y S₁ = Y S₂ := by rw [← hrange S₁, ← hrange S₂, h]
    ext b
    have hmem : ∀ S : Set B, b ∈ S ↔ (b : EuclideanSpace ℝ (Fin n)) ∈ Y S := by
      intro S
      constructor
      · intro hb
        exact Or.inr ⟨b, hb, rfl⟩
      · rintro (hbA | ⟨b', hb', hEq⟩)
        · exact (b.2.2 hbA).elim
        · have : b' = b := Subtype.ext hEq
          rwa [← this]
    rw [hmem S₁, hmem S₂, hYeq]
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ↥X
  let res : C(↥X, EuclideanSpace ℝ (Fin n)) → (D → EuclideanSpace ℝ (Fin n)) :=
    fun g d => g d
  have hres : Function.Injective res := by
    intro g₁ g₂ h
    apply DFunLike.ext
    intro x
    have heq : (g₁ : ↥X → EuclideanSpace ℝ (Fin n)) = g₂ :=
      g₁.continuous.ext_on hDdense g₂.continuous (fun d hd => congr_fun h ⟨d, hd⟩)
    exact congr_fun heq x
  have hmk_D : mk D ≤ aleph0 := by
    have : Countable D := hDcount.to_subtype
    exact mk_le_aleph0
  have hmk_E : mk (EuclideanSpace ℝ (Fin n)) ≤ continuum := by
    have heq : EuclideanSpace ℝ (Fin n) ≃ (Fin n → ℝ) := WithLp.equiv 2 (Fin n → ℝ)
    rw [mk_congr heq, mk_pi, prod_const, mk_fin,
      mk_real, lift_id, lift_id]
    calc continuum ^ (n : Cardinal)
        ≤ continuum ^ aleph0 :=
          power_le_power_left continuum_ne_zero natCast_lt_aleph0.le
      _ = continuum := by
          rw [← two_power_aleph0, ← power_mul, aleph0_mul_aleph0]
  have hmk_C : mk C(↥X, EuclideanSpace ℝ (Fin n)) ≤ continuum := by
    calc mk C(↥X, EuclideanSpace ℝ (Fin n))
        ≤ mk (D → EuclideanSpace ℝ (Fin n)) := mk_le_of_injective hres
      _ = mk (EuclideanSpace ℝ (Fin n)) ^ mk D := by simp
      _ ≤ continuum ^ aleph0 :=
          le_trans (power_le_power_right hmk_E)
            (power_le_power_left continuum_ne_zero hmk_D)
      _ = continuum := by
          rw [← two_power_aleph0, ← power_mul, aleph0_mul_aleph0]
  have hlt : continuum < continuum := by
    calc continuum
        < (2 : Cardinal) ^ continuum := cantor _
      _ ≤ (2 : Cardinal) ^ mk B := power_le_power_left (by norm_num) hcard
      _ = mk (Set B) := (mk_set).symm
      _ ≤ mk C(↥X, EuclideanSpace ℝ (Fin n)) := mk_le_of_injective hf
      _ ≤ continuum := hmk_C
  exact lt_irrefl _ hlt

/-- In particular, a continuous surjection from a puncture onto two
Cantor coordinates produces the required family via projection. -/
theorem cantor_projection {E : Type} [TopologicalSpace E] {D : Set E}
    (F : E → (ℕ → Bool) × (ℕ → Bool)) (h : ContinuousOn F D)
    (onto : SurjOn F D univ) :
    ∃ f : E → ℕ → Bool, ContinuousOn f D ∧
      ¬ {z : ℕ → Bool | continuum ≤ Cardinal.mk ↥{x ∈ D | f x = z}}.Countable := by
  refine ⟨fun x => (F x).1,h.fst,?_⟩
  have card : Cardinal.mk (ℕ → Bool) = continuum := by
    rw [mk_arrow,mk_bool,mk_nat,lift_id,lift_id,two_power_aleph0]
  have fibres (z : ℕ → Bool) :
      continuum ≤ Cardinal.mk ↥{x ∈ D | (F x).1 = z} := by
    let proj : {x ∈ D | (F x).1 = z} → ℕ → Bool := fun x => (F x).2
    have surj : Function.Surjective proj := by
      intro b
      obtain ⟨x,hx,eq⟩ := onto (show (z,b) ∈ Set.univ from mem_univ _)
      exact ⟨⟨x,hx,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩
    exact card.ge.trans (mk_le_of_surjective surj)
  intro small
  have all : (univ : Set (ℕ → Bool)).Countable := small.mono fun z _ => fibres z
  have := all.to_subtype
  have le : mk ↥(univ : Set (ℕ → Bool)) ≤ aleph0 := mk_le_aleph0
  rw [mk_univ,card] at le
  exact aleph0_lt_continuum.not_ge le

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R2.H1 := by
  intro n X con nt p hp f hf rich
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense ↥X
  let g : X → ℕ → Bool := fun x => f x
  have large : ∃ z : ℕ → Bool,
      continuum ≤ Cardinal.mk ↥{x ∈ X \ {p} | f x = z} ∧ z ∉ g '' D := by
    by_contra! h
    exact rich ((count.image g).mono (fun z hz => h z hz))
  obtain ⟨z,hz,avoid⟩ := large
  let A := {x ∈ X | x = p ∨ f x ≠ z}
  have sub : A ⊆ X := fun _ h => h.1
  have close : X ⊆ closure A := by
    have inc : D ⊆ (Subtype.val : X → EuclideanSpace ℝ (Fin n)) ⁻¹' closure A := by
      intro x hx
      exact subset_closure (s := A) ⟨x.2,Or.inr (fun eq => avoid ⟨x,hx,eq⟩)⟩
    have full := closure_minimal inc (isClosed_closure.preimage continuous_subtype_val)
    intro x hx
    exact full (dense (⟨x,hx⟩ : X))
  have ant : A.Nontrivial := by
    by_contra h
    have small := Set.not_nontrivial_iff.mp h
    rw [small.isClosed.closure_eq] at close
    exact h (nt.mono close)
  apply many_sets sub (Puncture.deleted_connected con hp f hf z) ant
  apply hz.trans
  apply Cardinal.mk_le_mk_of_subset
  rintro x ⟨⟨hx,ne⟩,eq⟩
  exact ⟨⟨hx,close hx⟩,fun h => h.2.elim ne (fun he => he eq)⟩
