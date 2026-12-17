import OMAReductions.R_opg_domination_in_plane_triangulations_R1_H2_R2

/-! Double count edges from the link of v to the surviving vertices. -/
namespace ResidualSize

theorem count :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 22 ≤ Fintype.card V →
    (∀ u : V, 5 ≤ (G.neighborSet u).ncard) →
    (∀ u w : V, u ≠ w → (G.neighborSet u ∩ G.neighborSet w).ncard ≤ 2) →
    ∀ (v : V) (R : Finset V), (∀ x, x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x) →
      10 < R.card ∧ ∀ x ∈ R, 3 ≤ (G.neighborSet x ∩ (R : Set V)).ncard := by
  classical
  intro V _ G hn hm hc v R hr
  let A := (G.neighborSet v).toFinset
  have ha (x) : x ∈ A ↔ G.Adj v x := by simp [A,SimpleGraph.mem_neighborSet]
  have splitting (x : V) :
      (G.neighborSet x ∩ insert v (G.neighborSet v)).ncard +
        (G.neighborSet x ∩ (R : Set V)).ncard = (G.neighborSet x).ncard := by
    have e : G.neighborSet x \ insert v (G.neighborSet v) =
        G.neighborSet x ∩ (R : Set V) := by
      ext z
      simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_inter_iff,Finset.mem_coe,
        hr,SimpleGraph.mem_neighborSet,not_or]
    rw [← e,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  have degree (x) (hx : x ∈ R) :
      3 ≤ (G.neighborSet x ∩ (R : Set V)).ncard := by
    obtain ⟨hne,hno⟩ := (hr x).mp hx
    have hnv : v ∉ G.neighborSet x := fun h => hno ((G.adj_comm x v).mp h)
    have hsub : G.neighborSet x ∩ insert v (G.neighborSet v) ⊆
        G.neighborSet x ∩ G.neighborSet v := by
      intro y hy
      rcases hy with ⟨h, rfl|e⟩
      · exact (hnv h).elim
      exact ⟨h,e⟩
    have hi := (Set.ncard_le_ncard hsub).trans (hc x v hne)
    have := splitting x
    have := hm x
    omega
  have hleft (x) (hx : x ∈ A) :
      2 ≤ (R.filter (fun y => G.Adj x y)).card := by
    have hne : x ≠ v := (ha x).mp hx |>.ne'
    have hsub : G.neighborSet x ∩ insert v (G.neighborSet v) ⊆
        insert v (G.neighborSet x ∩ G.neighborSet v) := by
      rintro y ⟨h,rfl|he⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨h,he⟩
    have hi := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
    have hsmall := hc x v hne
    have he := splitting x
    have hd := hm x
    have heq : (↑(R.filter fun y => G.Adj x y) : Set V) =
        G.neighborSet x ∩ (R : Set V) := by ext y; simp [and_comm,SimpleGraph.mem_neighborSet]
    rw [← Set.ncard_coe_finset,heq]
    omega
  have hright (y) (hy : y ∈ R) :
      (A.filter (fun x => G.Adj x y)).card ≤ 2 := by
    have heq : (↑(A.filter fun x => G.Adj x y) : Set V) =
        G.neighborSet y ∩ G.neighborSet v := by
      ext x; simp [ha,SimpleGraph.mem_neighborSet,and_comm,G.adj_comm]
    rw [← Set.ncard_coe_finset,heq]
    exact hc y v ((hr y).mp hy).1
  have cross : A.card*2 ≤ R.card*2 := by
    calc
      _ = ∑ _x ∈ A, 2 := by simp
      _ ≤ ∑ x ∈ A, (R.filter fun y => G.Adj x y).card := Finset.sum_le_sum hleft
      _ = ∑ y ∈ R, (A.filter fun x => G.Adj x y).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ _y ∈ R, 2 := Finset.sum_le_sum hright
      _ = _ := by simp
  have hall : R = Finset.univ \ insert v A := by
    ext x; simp [hr,ha,not_or]
  have hw : R.card = Fintype.card V - (A.card+1) := by
    conv => lhs;rw [hall]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Finset.card_insert_of_notMem (by simp [ha])]
  exact ⟨by omega,degree⟩

end ResidualSize

theorem OMA.solution : OMA.R_opg_domination_in_plane_triangulations_R1_H2_R2.H1 := ResidualSize.count
