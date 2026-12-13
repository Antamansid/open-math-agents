import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1

/-! Count singleton extensions E over bases disjoint from a triple.
Pair deficits force three strict inequalities and a full cube. The
number of such cubes improves the lower bound on total frequency. -/
namespace OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R2
open scoped Classical

def H1 : Prop := ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → ({x,y,z} : Set α) ∈ F →
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    let f := fun a : α => (F.filter fun A => a ∈ A).card
    F.card + (E x ∩ E y).card ≤ f x + f y + (E z).card

def H2 : Prop := ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → ({x,y,z} : Set α) ∈ F →
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    8 * ((E x ∩ E y) ∩ E z).card + 3 * ((E x).card + (E y).card + (E z).card) ≤
      F.card + 3 * ((E x ∩ E y).card + (E y ∩ E z).card + (E z ∩ E x).card)

def H3 : Prop := ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → ({x,y,z} : Set α) ∈ F →
    let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
    let E := fun a : α => D.filter fun A => insert a A ∈ F
    let f := fun a : α => (F.filter fun A => a ∈ A).card
    (¬ ∃ a : α, ({a} : Set α) ∈ F) →
    (¬ ∃ a b : α, a ≠ b ∧ ({a,b} : Set α) ∈ F) →
    (E x ∩ E y).card < (E z).card →
    (E y ∩ E z).card < (E x).card →
    (E z ∩ E x).card < (E y).card →
    0 < ((E x ∩ E y) ∩ E z).card →
    4 * (F.card + ((E x ∩ E y) ∩ E z).card) ≤ 3 * (f x + f y + f z) →
    ∃ a : α, F.card ≤ 2 * f a

theorem main : H1 → H2 → H3 → OMA.R_wp_frankl_conjecture_R2_H2_R1.H1 := by
  rintro h1 h2 h3 α F _ u _ s t ⟨x,y,z,xy,yz,xz,T⟩
  let D := F.filter fun A => Disjoint A ({x,y,z} : Set α)
  let E := fun a : α => D.filter fun A => insert a A ∈ F
  let f := fun a : α => (F.filter fun A => a ∈ A).card
  change ∃ a : α, F.card ≤ 2 * f a
  by_contra fail
  have rare (a : α) : 2 * f a < F.card := lt_of_not_ge (fun h => fail ⟨a,h⟩)
  have c1 : ({y,z,x} : Set α) = {x,y,z} := by ext; simp; tauto
  have c2 : ({z,x,y} : Set α) = {x,y,z} := by ext; simp; tauto
  have a : F.card + (E x ∩ E y).card ≤ f x + f y + (E z).card := h1 α F u x y z xy yz xz T
  have b : F.card + (E y ∩ E z).card ≤ f y + f z + (E x).card := by
    have q := h1 α F u y z x yz xz.symm xy.symm (c1.symm ▸ T)
    rw [c1] at q
    exact q
  have c : F.card + (E z ∩ E x).card ≤ f z + f x + (E y).card := by
    have q := h1 α F u z x y xz.symm xy yz.symm (c2.symm ▸ T)
    rw [c2] at q
    exact q
  have l : 8 * ((E x ∩ E y) ∩ E z).card + 3 * ((E x).card + (E y).card + (E z).card) ≤
      F.card + 3 * ((E x ∩ E y).card + (E y ∩ E z).card + (E z ∩ E x).card) := h2 α F u x y z xy yz xz T
  have i : (E x ∩ E y).card < (E z).card := by linarith only [a,rare x,rare y]
  have j : (E y ∩ E z).card < (E x).card := by linarith only [b,rare y,rare z]
  have k : (E z ∩ E x).card < (E y).card := by linarith only [c,rare z,rare x]
  apply fail
  apply h3 α F u x y z xy yz xz T s t i j k
  · have pick (w : α) (h : 0 < (E w).card) :
        ∃ A ∈ F, Disjoint A ({x,y,z} : Set α) ∧ insert w A ∈ F := by
      obtain ⟨A,hA⟩ := Finset.card_pos.mp h
      simpa only [E,D,Finset.mem_filter,and_assoc] using (show ∃ B, B ∈ E w from ⟨A,hA⟩)
    obtain ⟨A,ha,da,ia⟩ := pick x (Nat.zero_le _ |>.trans_lt j)
    obtain ⟨B,hb,db,ib⟩ := pick y (Nat.zero_le _ |>.trans_lt k)
    obtain ⟨C,hc,dc,ic⟩ := pick z (Nat.zero_le _ |>.trans_lt i)
    let U := A ∪ B ∪ C
    have huu : U ∈ F := u _ (u _ ha _ hb) _ hc
    have dis : Disjoint U ({x,y,z} : Set α) := Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨da,db⟩,dc⟩
    have extn (w : α) (L : Set α) (sub : L ⊆ U) (ins : insert w L ∈ F) : U ∈ E w := by
      have g := u _ ins _ huu
      rw [Set.insert_union,Set.union_eq_self_of_subset_left sub] at g
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huu,dis⟩,g⟩
    apply Finset.card_pos.mpr
    exact ⟨U,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨extn x A (fun _ h => Or.inl (Or.inl h)) ia,extn y B (fun _ h => Or.inl (Or.inr h)) ib⟩,
      extn z C (fun _ h => Or.inr h) ic⟩⟩
  · change 4 * (F.card + ((E x ∩ E y) ∩ E z).card) ≤ 3 * (f x + f y + f z)
    linarith only [a,b,c,l]

end OMA.R_wp_frankl_conjecture_R2_H2_R1_H1_R2

