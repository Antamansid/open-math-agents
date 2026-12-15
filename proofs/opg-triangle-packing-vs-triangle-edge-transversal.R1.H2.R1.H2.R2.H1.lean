import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2

/-! Subcubic covering by removing closed neighborhoods. The extra unit of slack
for clean low-degree residual families pays for a three-neighbor deletion. -/
namespace TwoForOne
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (R : α → α → Prop) [DecidableRel R] (H : α → β → Prop)

def links (A : Finset α) (x : α) := A.filter (R x)
def rest (A : Finset α) (x : α) := A \ insert x (links R A x)

def Clean (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ links R A x, ∀ z ∈ links R A x, ¬ R y z

def Cover (A : Finset α) (B : Finset β) := ∀ x ∈ A, ∃ b ∈ B, H x b

def Win (A : Finset α) (r : ℕ) : Prop :=
  ∃ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧
    ∃ B : Finset β, Cover H A B ∧ B.card + r ≤ 2*I.card

omit [DecidableEq α] in
theorem shrink {A D : Finset α} (sub : D ⊆ A) (x : α) :
    links R D x ⊆ links R A x := by
  intro y h
  exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem patch (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    {A : Finset α} {x : α} (hx : x ∈ A) {r t : ℕ}
    (w : Win R H (rest R A x) t)
    (step : ∃ U : Finset β, Cover H (insert x (links R A x)) U ∧ U.card + r ≤ 2+t) :
    Win R H A r := by
  obtain ⟨I,sub,indep,B,hit,budget⟩ := w
  obtain ⟨U,hu,cu⟩ := step
  have fresh (y) (hy : y ∈ I) : x ≠ y ∧ ¬ R x y := by
    obtain ⟨ya,out⟩ := mem_sdiff.mp (sub hy)
    exact ⟨fun h => out (mem_insert.mpr (Or.inl h.symm)),
           fun h => out (mem_insert_of_mem (mem_filter.mpr ⟨ya,h⟩))⟩
  have ix : x ∉ I := fun h => (fresh x h).1 rfl
  refine ⟨insert x I,insert_subset hx (sub.trans sdiff_subset),?_,B ∪ U,?_,?_⟩
  · intro y hy z hz
    rcases mem_insert.mp hy with rfl|hy'
    · rcases mem_insert.mp hz with rfl|hz'
      · exact irr _
      exact (fresh _ hz').2
    rcases mem_insert.mp hz with rfl|hz'
    · exact fun h => (fresh _ hy').2 (sym _ _ h)
    exact indep _ hy' _ hz'
  · intro y hy
    by_cases h : y ∈ insert x (links R A x)
    · obtain ⟨b,hb,e⟩ := hu y h
      exact ⟨b,mem_union_right _ hb,e⟩
    obtain ⟨b,hb,e⟩ := hit y (mem_sdiff.mpr ⟨hy,h⟩)
    exact ⟨b,mem_union_left _ hb,e⟩
  · rw [card_insert_of_notMem ix]
    have := card_union_le B U
    omega

theorem star (x : α) (S : Finset α) (hx : ∃ b, H x b)
    (pair : ∀ y ∈ S, ∃ b, H x b ∧ H y b) :
    ∃ B : Finset β, Cover H (insert x S) B ∧ B.card ≤ max 1 S.card := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · subst S
    obtain ⟨b,hb⟩ := hx
    refine ⟨{b},?_,by simp⟩
    intro a ha
    simp at ha
    exact ⟨b,mem_singleton_self _,ha.symm ▸ hb⟩
  choose f h1 h2 using pair
  let B := S.attach.image (fun a => f a.val a.property)
  have pick (a : α) (ha : a ∈ S) : f a ha ∈ B := mem_image.mpr
    ⟨⟨a,ha⟩,mem_attach _ _,rfl⟩
  refine ⟨B,?_,card_image_le.trans (by simp)⟩
  intro a ha
  rcases mem_insert.mp ha with e|h
  · subst a
    exact ⟨_,pick y hy,h1 _ _⟩
  exact ⟨_,pick a h,h2 _ _⟩

theorem cheap (A : Finset α) (single : ∀ x ∈ A, ∃ b, H x b)
    (pair : ∀ x ∈ A, ∀ y ∈ A, R x y → ∃ b, H x b ∧ H y b)
    (irr : ∀ x, ¬ R x x)
    (small : ∀ x ∈ A, (links R A x).card ≤ 3) (bad : ¬Clean R A) :
    ∃ x ∈ A, ∃ B : Finset β, Cover H (insert x (links R A x)) B ∧ B.card ≤ 2 := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := bad
  obtain ⟨b,by',bz⟩ := pair y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 e
  have ne : z ≠ y := by rintro rfl; exact irr _ e
  let L := ((links R A x).erase y).erase z
  have sub : L ⊆ links R A x := (erase_subset _ _).trans (erase_subset _ _)
  have one : L.card ≤ 1 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hz⟩),card_erase_of_mem hy]
    have := small x hx
    omega
  obtain ⟨B,cover,card⟩ := star H x L (single _ hx) (fun u hu => pair _ hx _
    (mem_filter.mp (sub hu)).1 (mem_filter.mp (sub hu)).2)
  refine ⟨x,hx,insert b B,?_,(card_insert_le _ _).trans (by omega)⟩
  intro u hu
  by_cases uy : u = y
  · exact ⟨b,mem_insert_self _ _,uy.symm ▸ by'⟩
  by_cases uz : u = z
  · exact ⟨b,mem_insert_self _ _,uz.symm ▸ bz⟩
  have ul : u ∈ insert x L := by
    rcases mem_insert.mp hu with ux|hh
    · exact mem_insert.mpr (.inl ux)
    exact mem_insert_of_mem (mem_erase.mpr ⟨uz,mem_erase.mpr ⟨uy,hh⟩⟩)
  obtain ⟨e,he,h⟩ := cover _ ul
  exact ⟨e,mem_insert_of_mem he,h⟩
theorem solve (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (A : Finset α) (single : ∀ x ∈ A, ∃ b, H x b)
    (pair : ∀ x ∈ A, ∀ y ∈ A, R x y → ∃ b, H x b ∧ H y b)
    (small : ∀ x ∈ A, (links R A x).card ≤ 3) :
    ∀ r ≤ 1, (r=1 → Clean R A ∧ ∃ x ∈ A, (links R A x).card ≤ 2) → Win R H A r := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro r hr bonus
    have recurse (x : α) (hx : x ∈ A) (s : ℕ) (hs : s ≤ 1)
        (bonus' : s=1 → Clean R (rest R A x) ∧
          ∃ y ∈ rest R A x, (links R (rest R A x) y).card ≤ 2) :
        Win R H (rest R A x) s := by
      have sub : rest R A x ⊆ A := sdiff_subset
      have strict := (ssubset_iff_of_subset sub).mpr ⟨x,hx,by simp [rest]⟩
      exact ih _ strict (fun y hy => single _ (sub hy))
        (fun a ha b hb => pair _ (sub ha) _ (sub hb))
        (fun y hy => (card_le_card (shrink R sub y)).trans (small y (sub hy))) s hs bonus'
    by_cases clean : Clean R A
    swap
    · have r0 : r = 0 := by
        have h : r ≠ 1 := fun e => clean (bonus e).1
        omega
      obtain ⟨x,hx,B,hit,cost⟩ := cheap R H A single pair irr small clean
      apply patch R H sym irr hx (recurse x hx 0 (by decide) (by simp))
      exact ⟨B,hit,by omega⟩
    rcases A.eq_empty_or_nonempty with emp|ne
    · have r0 : r = 0 := by
        by_contra hn
        obtain ⟨x,hx,_⟩ := (bonus (by omega)).2
        simp [emp] at hx
      subst A
      exact ⟨∅,Subset.rfl,by simp,∅,by simp [Cover],by simp [r0]⟩
    have localCost (x) (hx : x ∈ A) :
        ∃ B, Cover H (insert x (links R A x)) B ∧ B.card ≤ max 1 (links R A x).card :=
      star H x _ (single _ hx) (fun y hy =>
        pair x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    by_cases low : ∃ x ∈ A, (links R A x).card ≤ 1
    · obtain ⟨x,hx,le⟩ := low
      obtain ⟨B,hit,cost⟩ := localCost x hx
      apply patch R H sym irr hx (recurse x hx 0 (by decide) (by simp))
      exact ⟨B,hit,by omega⟩
    push Not at low
    have choice : ∃ x ∈ A, (links R A x).card + r ≤ 3 := by
      by_cases h : r=1
      · obtain ⟨x,hx,e⟩ := (bonus h).2
        exact ⟨x,hx,by omega⟩
      obtain ⟨x,hx⟩ := ne
      have := small x hx
      exact ⟨x,hx,by omega⟩
    obtain ⟨x,hx,che⟩ := choice
    obtain ⟨B,hit,cost⟩ := localCost x hx
    apply patch R H sym irr hx (recurse x hx 1 (by decide) ?_)
    · exact ⟨B,hit,by omega⟩
    intro _
    have sub : rest R A x ⊆ A := sdiff_subset
    refine ⟨fun a ha b hb c hc => clean _ (sub ha) _ (shrink R sub _ hb) _ (shrink R sub _ hc),?_⟩
    obtain ⟨y,hy⟩ := card_pos.mp (by have := low x hx; omega : 0 < (links R A x).card)
    have ya := (mem_filter.mp hy).1
    obtain ⟨z,hz,zx⟩ := exists_mem_ne (low y ya) x
    have za := (mem_filter.mp hz).1
    have zr : z ∈ rest R A x := mem_sdiff.mpr ⟨za,fun h => by
      rcases mem_insert.mp h with e|e
      · exact zx e
      exact clean x hx y hy z e (mem_filter.mp hz).2⟩
    have strict := (ssubset_iff_of_subset (shrink R sub z)).mpr
      ⟨y,mem_filter.mpr ⟨ya,sym _ _ (mem_filter.mp hz).2⟩,fun h =>
        (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_of_mem hy)⟩
    have := card_lt_card strict
    have := small z za
    exact ⟨z,zr,by omega⟩
end TwoForOne
theorem TwoForOne.general : ∀ (α β : Type) [DecidableEq α] [DecidableEq β]
    (R : α → α → Prop) [DecidableRel R] (H : α → β → Prop),
    (∀ x y, R x y → R y x) → (∀ x, ¬ R x x) →
    ∀ A : Finset α, (∀ x ∈ A, ∃ b, H x b) →
      (∀ x ∈ A, ∀ y ∈ A, R x y → ∃ b, H x b ∧ H y b) →
      (∀ x ∈ A, (A.filter (R x)).card ≤ 3) →
      ∃ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧
        ∃ B : Finset β, (∀ x ∈ A, ∃ b ∈ B, H x b) ∧ B.card ≤ 2*I.card :=
  fun _ _ _ _ R _ H sym irr A single pair small =>
    TwoForOne.solve R H sym irr A single pair small 0 (by decide) (by simp)

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2.H1 := TwoForOne.general
