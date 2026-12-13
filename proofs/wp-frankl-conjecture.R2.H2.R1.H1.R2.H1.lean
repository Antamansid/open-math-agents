import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1_H1_R2

namespace Triple

open Finset
open scoped Classical

theorem collisions {α : Type} (x y z : α) (F : Finset (Set α))
    (h : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (T : ({x,y,z} : Set α) ∈ F) :
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := D.filter fun A => insert z A ∈ F
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let B := F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A
    N.card ≤ B.card + E.card := by
  intro D E N B
  have sub : E ⊆ N := by
    intro A a
    simp only [N,E,D,mem_filter,Set.disjoint_insert_right,Set.disjoint_singleton_right] at a ⊢
    exact ⟨a.1.1,a.1.2.1,a.1.2.2.1⟩
  suffices (N \ E).card ≤ B.card by
    rw [← card_sdiff_add_card_eq_card sub]
    omega
  apply card_le_card_of_injOn (fun A => A ∪ ({x,y,z} : Set α))
  · intro A a
    obtain ⟨m,_⟩ := mem_sdiff.mp a
    exact mem_filter.mpr ⟨h _ (mem_filter.mp m).1 _ T,by simp⟩
  · have cut (A L : Set α) (a : A ∈ N \ E) (l : L ∈ N \ E)
        (eq : A ∪ ({x,y,z} : Set α) = L ∪ {x,y,z}) : A ⊆ L := by
      obtain ⟨a,_⟩ := mem_sdiff.mp a
      obtain ⟨l,no⟩ := mem_sdiff.mp l
      obtain ⟨ha,ax,ay⟩ := mem_filter.mp a
      obtain ⟨hl,lx,ly⟩ := mem_filter.mp l
      have same (w : α) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) : w ∈ A ↔ w ∈ L := by
        simpa [wx,wy,wz] using Set.ext_iff.mp eq w
      intro w hw
      have wx : w ≠ x := fun e => ax (e ▸ hw)
      have wy : w ≠ y := fun e => ay (e ▸ hw)
      by_cases wz : w = z
      · subst w
        by_contra lz
        apply no
        have ins : insert z L = A := by
          ext v
          by_cases vz : v=z
          · simp [vz,hw]
          by_cases vx : v=x
          · simp [vx,ax,lx,show x ≠ z from vx ▸ vz]
          by_cases vy : v=y
          · simp [vy,ay,ly,show y ≠ z from vy ▸ vz]
          simp [vz,same v vx vy vz]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by simp [lx,ly,lz]⟩,ins.symm ▸ ha⟩
      exact (same w wx wy wz).mp hw
    intro A a L l eq
    exact Set.Subset.antisymm (cut A L a l eq) (cut L A l a eq.symm)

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

theorem balance : ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → ({x,y,z} : Set α) ∈ F →
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    let f := fun a : α => (F.filter fun A => a ∈ A).card
    F.card + (E x ∩ E y).card ≤ f x + f y + (E z).card := by
  intro α F h x y z _ yz xz T D E f
  have a := collisions x y z F h T
  have b := pairs x y z F yz xz h
  have c : F.card + (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card +
        (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card =
      f x + f y + (F.filter fun A => x ∉ A ∧ y ∉ A).card := by
    unfold f
    simp only [card_filter]
    rw [show F.card = ∑ _A ∈ F, (1:ℕ) by simp]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp [hx,hy,hz]
  unfold f E D
  dsimp only at a b c
  unfold f at c
  linarith only [a,b,c]

end Triple

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R2.H1 := by
  exact Triple.balance

