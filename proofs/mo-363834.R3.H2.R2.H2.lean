import OMAReductions.R_mo_363834_R3_H2_R2
import Mathlib

/-! A translation period supplies a quotient ordering problem and a
cyclic fiber. This also covers periods of composite order. -/
namespace CircularPeriod

theorem decompose (G : Type) [AddCommGroup G] [Fintype G] (odd : Odd (Fintype.card G))
    (A : Finset G) (g : G) (ne : g ≠ 0) (stable : ∀ a ∈ A, a + g ∈ A) :
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q), Odd (Fintype.card Q) ∧
        ∃ (π : G →+ Q) (B : Finset Q) (C : Finset G) (r : B → G) (e : B × C ≃ A),
          3 ≤ C.card ∧ (∃ f : Fin C.card ≃ C, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) ∧
          (∀ b, π (r b) = b.val) ∧ (∀ c ∈ C, π c = 0) ∧
          (∀ b c, (e (b,c) : G) = r b + c.val) := by
  classical
  let K := AddSubgroup.zmultiples g
  let Q := G ⧸ K
  let _ : Fintype Q := Fintype.ofFinite Q
  let π := QuotientAddGroup.mk' K
  have oq : Odd (Fintype.card Q) := odd.of_dvd_nat (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact K.card_quotient_dvd_card)
  have zg : π g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr (AddSubgroup.mem_zmultiples g)
  let B := A.image π
  let C := (Finset.univ : Finset (Fin (addOrderOf g))).image (fun i => i.val • g)
  have inj : Function.Injective (fun i : Fin (addOrderOf g) => i.val • g) := by
    intro i j h
    exact Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp h).eq_of_lt_of_lt i.isLt j.isLt)
  have sz : C.card = addOrderOf g := by
    simp only [C,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have big : 3 ≤ C.card := by
    have o := odd.of_dvd_nat (addOrderOf_dvd_card (x:=g))
    have p := addOrderOf_pos g
    have ng : addOrderOf g ≠ 1 := by
      intro eq
      have z := addOrderOf_nsmul_eq_zero g
      rw [eq,one_smul] at z
      exact ne z
    obtain ⟨k,hk⟩ := o
    omega
  have rep (b : B) : ∃ a : G, a ∈ A ∧ π a = b.val := Finset.mem_image.mp b.property
  choose r hr using rep
  have shift (a : G) (ha : a ∈ A) (n : ℕ) : a + n • g ∈ A := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [succ_nsmul,← add_assoc] using stable _ ih
  have zc (c : G) (hc : c ∈ C) : π c = 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    rw [map_nsmul,zg,smul_zero]
  have mem (x : G) (hx : π x = 0) : x ∈ C := by
    let u : Fin (addOrderOf g) → K :=
      fun i => ⟨i.val • g, K.nsmul_mem (AddSubgroup.mem_zmultiples g) _⟩
    have bij : Function.Bijective u := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun _ _ h => inj (congrArg Subtype.val h),by
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
        exact (Nat.card_zmultiples g).symm⟩
    obtain ⟨i,hi⟩ := bij.2 ⟨x,(QuotientAddGroup.eq_zero_iff x).mp hx⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have well (b : B) (c : C) : r b + c.val ∈ A := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c.property
    rw [← hi]
    exact shift _ (hr b).1 _
  let f : B × C → A := fun x => ⟨r x.1 + x.2.val,well _ _⟩
  have val (b : B) (c : C) : π (r b+c.val) = b.val := by
    rw [map_add,(hr b).2,zc _ c.property,add_zero]
  have fbij : Function.Bijective f := by
    constructor
    · rintro ⟨b,c⟩ ⟨b',c'⟩ eq
      have e : r b + c.val = r b' + c'.val := congrArg Subtype.val eq
      have same : b=b' := Subtype.ext (by rw [← val b c,e,val])
      subst b'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
    · intro a
      let b : B := ⟨π a.val,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
      have z : π (a.val-r b) = 0 := by
        rw [map_sub,(hr b).2]
        exact sub_self _
      exact ⟨(b,⟨a.val-r b,mem _ z⟩),Subtype.ext (show r b+(a.val-r b) = a.val by abel)⟩
  refine ⟨Q,_,_,oq,π,B,C,r,Equiv.ofBijective f fbij,big,?_,fun b => (hr b).2,zc,fun _ _ => rfl⟩
  apply CircularSums.all_progressions C odd big
  let u : Fin C.card → C := fun i =>
    ⟨i.val • g,Finset.mem_image.mpr ⟨finCongr sz i,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun i j h => (finCongr sz).injective (inj (a₁:=finCongr sz i) (a₂:=finCongr sz j)
      (congrArg Subtype.val h)),by simp⟩
  exact ⟨Equiv.ofBijective u bij,0,g,fun i => (zero_add _).symm⟩

end CircularPeriod

theorem OMA.solution : OMA.R_mo_363834_R3_H2_R2.H2 := by
  exact CircularPeriod.decompose

