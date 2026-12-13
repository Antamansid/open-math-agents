import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1_H1_R2

namespace Triple

open Finset
open scoped Classical

theorem pairs {α : Type} (x y z : α) (F : Finset (Set α)) (yz : y ≠ z) (xz : x ≠ z)
    (h : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    (E x ∩ E y).card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
  intro D E
  have facts (A : Set α) (a : A ∈ E x ∩ E y) :
      x ∉ A ∧ y ∉ A ∧ z ∉ A ∧ insert x (insert y A) ∈ F := by
    simp only [E,D,mem_inter,mem_filter,Set.disjoint_insert_right,Set.disjoint_singleton_right] at a
    have u := h _ a.1.2 _ a.2.2
    rw [show (insert x A ∪ insert y A : Set α) = insert x (insert y A) by ext; simp;tauto] at u
    exact ⟨a.1.1.2.1,a.1.1.2.2.1,a.1.1.2.2.2,u⟩
  apply card_le_card_of_injOn (fun A => insert x (insert y A))
  · intro A a
    obtain ⟨_,_,az,m⟩ := facts A a
    exact mem_filter.mpr ⟨m,by simp [az,yz.symm,xz.symm]⟩
  · intro A a B b eq
    obtain ⟨ax,ay,_,_⟩ := facts A a
    obtain ⟨bx,byy,_,_⟩ := facts B b
    ext w
    by_cases wx : w=x
    · simp [wx,ax,bx]
    by_cases wy : w=y
    · simp [wy,ay,byy]
    simpa [wx,wy] using Set.ext_iff.mp eq w

theorem singles {α : Type} (x y z : α) (F : Finset (Set α)) (xy : x ≠ y) (xz : x ≠ z) :
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    (D.filter fun A => insert x A ∈ F).card ≤
    (F.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).card := by
  intro D
  apply card_le_card_of_injOn (fun A => insert x A)
  · intro A a
    change A ∈ D.filter _ at a
    simp only [D,mem_filter,Set.disjoint_insert_right,Set.disjoint_singleton_right] at a
    exact mem_filter.mpr ⟨a.2,by simp [a.1.2.2.1,a.1.2.2.2,xy.symm,xz.symm]⟩
  · intro A a B b eq
    have ax : x ∉ A := (Set.disjoint_insert_right.mp (mem_filter.mp (mem_filter.mp a).1).2).1
    have bx : x ∉ B := (Set.disjoint_insert_right.mp (mem_filter.mp (mem_filter.mp b).1).2).1
    ext w
    by_cases wx : w=x
    · simp [wx,ax,bx]
    simpa [wx] using Set.ext_iff.mp eq w

theorem tops {α : Type} (x y z : α) (F : Finset (Set α))
    (h : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (T : ({x,y,z} : Set α) ∈ F) :
    (F.filter fun A => Disjoint A ({x,y,z} : Set α)).card ≤
    (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card := by
  apply card_le_card_of_injOn (fun A => A ∪ ({x,y,z} : Set α))
  · intro A a
    exact mem_filter.mpr ⟨h _ (mem_filter.mp a).1 _ T,by simp⟩
  · intro A a B b eq
    change A ∪ ({x,y,z} : Set α) = B ∪ {x,y,z} at eq
    have da := (mem_filter.mp a).2
    have db := (mem_filter.mp b).2
    exact Set.Subset.antisymm
      (fun w hw => (show w ∈ B ∪ ({x,y,z} : Set α) from eq ▸ Set.mem_union_left _ hw).resolve_right
        (Set.disjoint_left.mp da hw))
      (fun w hw => (show w ∈ A ∪ ({x,y,z} : Set α) from eq.symm ▸ Set.mem_union_left _ hw).resolve_right
        (Set.disjoint_left.mp db hw))

set_option maxHeartbeats 600000 in
theorem cube : ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → ({x,y,z} : Set α) ∈ F →
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    8 * ((E x ∩ E y) ∩ E z).card + 3 * ((E x).card + (E y).card + (E z).card) ≤
      F.card + 3 * ((E x ∩ E y).card + (E y ∩ E z).card + (E z ∩ E x).card) := by
  intro α F h x y z xy yz xz T D E
  have count : 8 * ((E x ∩ E y) ∩ E z).card + 2 * ((E x).card + (E y).card + (E z).card) ≤
      2 * D.card + 4 * ((E x ∩ E y).card + (E y ∩ E z).card + (E z ∩ E x).card) := by
    unfold E
    rw [show D.card = ∑ _A ∈ D, (1:ℕ) by simp]
    simp only [← filter_and,card_filter,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro A _
    by_cases ax : insert x A ∈ F <;> by_cases ay : insert y A ∈ F <;>
      by_cases az : insert z A ∈ F <;> simp [ax,ay,az]
  have total : F.card = D.card +
      (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card +
      (F.filter fun A => x ∈ A ∧ y ∉ A ∧ z ∉ A).card +
      (F.filter fun A => y ∈ A ∧ z ∉ A ∧ x ∉ A).card +
      (F.filter fun A => z ∈ A ∧ x ∉ A ∧ y ∉ A).card +
      (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card +
      (F.filter fun A => y ∈ A ∧ z ∈ A ∧ x ∉ A).card +
      (F.filter fun A => z ∈ A ∧ x ∈ A ∧ y ∉ A).card := by
    unfold D
    rw [show F.card = ∑ _A ∈ F, (1:ℕ) by simp]
    simp only [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases ax : x ∈ A <;> by_cases ay : y ∈ A <;> by_cases az : z ∈ A <;> simp [ax,ay,az]
  have c1 : ({y,z,x} : Set α) = {x,y,z} := by ext; simp; tauto
  have c2 : ({z,x,y} : Set α) = {x,y,z} := by ext; simp; tauto
  have sx := singles x y z F xy xz
  have sy := singles y z x F yz xy.symm
  have sz := singles z x y F xz.symm yz.symm
  have px := pairs x y z F yz xz h
  have py := pairs y z x F xz.symm xy.symm h
  have pz := pairs z x y F xy yz.symm h
  rw [c1] at sy py
  rw [c2] at sz pz
  have tp := tops x y z F h T
  dsimp only at sx sy sz px py pz
  unfold E D at count ⊢
  unfold D at total
  linarith only [count,total,sx,sy,sz,px,py,pz,tp]

end Triple

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R2.H2 := by
  exact Triple.cube

