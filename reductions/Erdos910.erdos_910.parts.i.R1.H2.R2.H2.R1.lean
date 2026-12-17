import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R2

/-! Deleting a connected obstacle B leaves a component through a fixed point p.
If all of B accumulates on that component, the intermediate sets already
outnumber the possible copies. Otherwise a single point of a countable dense
set witnesses that every connected set joining it to p must meet B.
This yields a countable colouring obstruction for rooted connected covers. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H2_R1

open Set Cardinal
open scoped Cardinal
open OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

variable {E : Type} [MetricSpace E] {X : Set E}

/-- The cardinal bound forces a whole open region behind each obstacle. -/
def H1 : Prop :=
  ∀ (A : Type) [MetricSpace A] (Y : Set A),
    Cardinal.mk {Z : Set A // Z ⊆ Y ∧ IsConnected Z ∧ Z.Nontrivial} ≤ 𝔠 →
    ∀ p ∈ Y, ∀ B ⊆ Y, IsConnected B → B.Nontrivial → p ∉ B →
    ∃ U : Set A, IsOpen U ∧ (U ∩ B).Nonempty ∧
      ∀ C ⊆ Y, IsConnected C → p ∈ C → (C ∩ U).Nonempty → (C ∩ B).Nonempty

theorem few_components [SecondCountableTopology E] (h : H1)
    (hs : Cardinal.mk {Z : Set E // Z ⊆ X ∧ IsConnected Z ∧ Z.Nontrivial} ≤ 𝔠)
    {p : E} (hp : p ∈ X) :
    ∀ (I : Type) (B : I → {D : Set E // D ⊆ X ∧ IsConnected D ∧ D.Nontrivial ∧ p ∉ D}),
      Pairwise (fun i j => Disjoint (B i).val (B j).val) →
      (Set.range fun i => connectedComponentIn (X \ (B i).val) p).Countable := by
  intro I B hdis
  obtain ⟨T, ht, _, hd⟩ := TopologicalSpace.exists_countable_basis E
  have pick (i : I) : ∃ U : T, (U.val ∩ (B i).val).Nonempty ∧
      ∀ C ⊆ X, IsConnected C → p ∈ C → (C ∩ U.val).Nonempty → (C ∩ (B i).val).Nonempty := by
    obtain ⟨U, hu, ⟨b, hb, hB⟩, hblock⟩ :=
      h E X hs p hp (B i).val (B i).2.1 (B i).2.2.1 (B i).2.2.2.1 (B i).2.2.2.2
    obtain ⟨V, hv, hbv, hsub⟩ := hd.exists_subset_of_mem_open hb hu
    refine ⟨⟨V, hv⟩, ⟨b, hbv, hB⟩, ?_⟩
    rintro C hc hcc hpc ⟨x, hxc, hxv⟩
    exact hblock C hc hcc hpc ⟨x, hxc, hsub hxv⟩
  choose U hu hblock using pick
  let W := fun i => connectedComponentIn (X \ (B i).val) p
  have sub (i j : I) (he : U i = U j) : W i ⊆ W j := by
    by_cases hij : i = j
    · exact hij ▸ Subset.rfl
    have hw : W i ⊆ X \ (B i).val := connectedComponentIn_subset _ _
    have hpw : p ∈ W i := mem_connectedComponentIn ⟨hp, (B i).2.2.2.2⟩
    have hc : IsConnected (W i) := ⟨⟨p, hpw⟩, isPreconnected_connectedComponentIn⟩
    apply hc.isPreconnected.subset_connectedComponentIn hpw
    intro x hx
    refine ⟨(hw hx).1, fun hxb => ?_⟩
    have hun := hc.union (show (W i ∩ (B j).val).Nonempty from ⟨x, hx, hxb⟩) (B j).2.2.1
    obtain ⟨b, hb, hb'⟩ := hu j
    rw [← he] at hb
    obtain ⟨y, hy, hy'⟩ := hblock i (W i ∪ (B j).val)
      (union_subset (fun _ hz => (hw hz).1) (B j).2.1) hun
      (Or.inl hpw) ⟨b, Or.inr hb', hb⟩
    rcases hy with hy | hy
    · exact (hw hy).2 hy'
    · exact disjoint_left.mp (hdis hij) hy' hy
  have eq (i j : I) (he : U i = U j) : W i = W j :=
    Subset.antisymm (sub i j he) (sub j i he.symm)
  have pick' (w : Set.range W) : ∃ i, W i = w.val := w.property
  choose k hk using pick'
  have := ht.to_subtype
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := fun w => U (k w))
  intro a b hab
  exact Subtype.ext ((hk a).symm.trans ((eq (k a) (k b) hab).trans (hk b)))

/-- Remaining case with countable variation of the component through
every point, even when working inside an arbitrary subspace. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    ¬ (∃ a b : EuclideanSpace ℝ (Fin n), a ≠ b ∧ segment ℝ a b ⊆ X) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) // Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ i, F i ⊆ X ∧ IsConnected (F i) ∧
      (F i).Nontrivial ∧ Nonempty (F i ≃ₜ X)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j) ∧ ¬ F i ⊆ closure (F j))) →
    (∀ Y ⊆ X, ∀ p ∈ Y, ∀ (I : Type) (B : I → {D : Set (EuclideanSpace ℝ (Fin n)) // D ⊆ Y ∧ IsConnected D ∧ D.Nontrivial ∧ p ∉ D}),
      Pairwise (fun i j => Disjoint (B i).val (B j).val) →
      (Set.range fun i => connectedComponentIn (Y \ (B i).val) p).Countable) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2.H2 := by
  intro h1 h2 n A hc hn hseg hsmall hcopy
  apply h2 n A hc hn hseg hsmall hcopy
  intro Y hy p hp
  apply few_components h1 _ hp
  let f : {Z : Set (EuclideanSpace ℝ (Fin n)) // Z ⊆ Y ∧ IsConnected Z ∧ Z.Nontrivial} →
      {Z : Set (EuclideanSpace ℝ (Fin n)) // Z ⊆ A ∧ IsConnected Z ∧ Z.Nontrivial} :=
    fun Z => ⟨Z.val, Z.property.1.trans hy, Z.property.2⟩
  have hf : Function.Injective f := by
    intro a b he
    have hv := congrArg Subtype.val he
    exact Subtype.ext hv
  exact (Cardinal.mk_le_of_injective hf).trans hsmall

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H2_R1
