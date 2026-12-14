import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib

namespace HodgeSeparation
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1

theorem separate :
  ∀ (n k : ℕ) (X : Set (HSpace n)),
    (∀ A B : Set (HSpace n), SmallSupport n k A → SmallSupport n k B →
      SmallSupport n k (A ∪ B)) →
    ∀ c : Chain (2*k) (HSpace n),
      (∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → φ (boundary (2*k) b) = 0) →
        (∀ Y ⊆ X, SmallSupport n k Y → ∀ a : Chain (2*k) (HSpace n),
          ChainIn Y a → IsCycle a → φ a = 0) → φ c = 0) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c-a := by
  intro n k X merge c hc
  have smulIn {j : ℕ} {Y : Set (HSpace n)} {a : Chain j (HSpace n)}
      (r : ℚ) (ha : ChainIn Y a) : ChainIn Y (r • a) := by
    intro s hs
    exact ha s (fun h => hs (by simp [Finsupp.smul_apply,h]))
  have addIn {j : ℕ} {Y Z : Set (HSpace n)} {a b : Chain j (HSpace n)}
      (ha : ChainIn Y a) (hb : ChainIn Z b) : ChainIn (Y ∪ Z) (a+b) := by
    intro s hs t
    by_cases h : a s = 0
    · exact Or.inr (hb s (fun e => hs (by simp [h,e])) t)
    exact Or.inl (ha s h t)
  have cycle0 (j : ℕ) : IsCycle (0 : Chain j (HSpace n)) := by
    cases j <;> simp [IsCycle]
  have cycleAdd {j : ℕ} {a b : Chain j (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
      IsCycle (a+b) := by
    cases j with
    | zero => trivial
    | succ i =>
      change boundary i (a+b) = 0
      rw [map_add,show boundary i a = 0 from ha,show boundary i b = 0 from hb,add_zero]
  have cycleSmul {j : ℕ} {a : Chain j (HSpace n)} (r : ℚ) (ha : IsCycle a) :
      IsCycle (r • a) := by
    cases j with
    | zero => trivial
    | succ i =>
      change boundary i (r • a) = 0
      rw [map_smul,show boundary i a = 0 from ha,smul_zero]
  let S : Submodule ℚ (Chain (2*k) (HSpace n)) := {
    carrier := {a | ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y a ∧ IsCycle a}
    zero_mem' := ⟨∅,Set.empty_subset _,⟨projAlg_empty n,0,by simp⟩,
      by simp [ChainIn],cycle0 _⟩
    add_mem' := by
      rintro a b ⟨Y,hy,sy,ay,ca⟩ ⟨Z,hz,sz,bz,cb⟩
      exact ⟨Y ∪ Z,Set.union_subset hy hz,merge Y Z sy sz,addIn ay bz,cycleAdd ca cb⟩
    smul_mem' := by
      rintro r a ⟨Y,hy,sy,ay,ca⟩
      exact ⟨Y,hy,sy,smulIn r ay,cycleSmul r ca⟩ }
  let B : Submodule ℚ (Chain (2*k+1) (HSpace n)) := {
    carrier := {b | ChainIn X b}
    zero_mem' := by simp [ChainIn]
    add_mem' := fun {a b} ha hb => by
      simpa only [Set.mem_ofPred_eq,Set.union_self] using addIn (a:=a) (b:=b) (Y:=X) (Z:=X) ha hb
    smul_mem' := fun r _ h => smulIn r h }
  have mem : c ∈ S ⊔ B.map (boundary (2*k)) := by
    by_contra hn
    obtain ⟨φ,hne,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hne
    refine hc φ (fun b hb => ?_) (fun Y hY hs a ha hcy => ?_)
    · exact hker (Submodule.mem_sup_right (show boundary (2*k) b ∈ B.map (boundary (2*k))
        from ⟨b,hb,rfl⟩))
    · exact hker (Submodule.mem_sup_left (show a ∈ S from ⟨Y,hY,hs,ha,hcy⟩))
  obtain ⟨a,⟨Y,hY,hs,ha,ca⟩,_,⟨b,hb,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  exact ⟨Y,hY,hs,a,ha,ca,b,hb,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)⟩

end HodgeSeparation

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2.H2 := HodgeSeparation.separate
