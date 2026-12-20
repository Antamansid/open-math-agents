import OMAReductions.R_OpenQuantumProblem35_ame_8_10_open_R2_H1_R1
import Mathlib

/-! Unique completion of a nonlinear packing with at most three holes.

The unused tuples in every four-column projection have compatible
marginals. A symbol occurring exactly once among those tuples determines
one candidate word. On a projection omitting its distinguished column
all four triples must still occur among the missing tuples. Failure of
the full tuple to occur would require four distinct holes. The candidate
is therefore admissible and forced in every completion. Iterate. -/

namespace MissingFour
open Finset
abbrev I := Fin 8
abbrev A := Fin 10
abbrev W := I → A

def cut (S : Finset I) (x : W) : W := fun i => if i ∈ S then x i else 0
def box (S : Finset I) (z : W) : Finset W :=
  Fintype.piFinset (fun i => if i ∈ S then (univ : Finset A) else {z i})
def holes (C : Finset W) (S : Finset I) := box S 0 \ C.image (cut S)
def good (C : Finset W) : Prop := ∀ S : Finset I, S.card = 4 → Set.InjOn (cut S) C

lemma box_mem {x z : W} {S : Finset I} :
    x ∈ box S z ↔ ∀ i, i ∉ S → x i = z i := by
  rw [box,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

lemma box_card (S : Finset I) (z : W) : (box S z).card = 10 ^ S.card := by
  rw [box,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_univ,Fintype.card_fin,card_singleton]
  simp [Finset.prod_ite_mem]

lemma cut_eq {x y : W} {S : Finset I} :
    cut S x = cut S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    simpa [cut,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [cut,hi,h i hi]
    · simp [cut,hi]

lemma cut_box (x : W) (S : Finset I) : cut S x ∈ box S 0 :=
  box_mem.mpr fun i hi => by simp [cut,hi]

lemma hole_card {C : Finset W} (hg : good C) {S : Finset I} (hs : S.card = 4) :
    (holes C S).card = 10000 - C.card := by
  have sub : C.image (cut S) ⊆ box S 0 := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact cut_box z S
  rw [holes,card_sdiff_of_subset sub,box_card,hs,card_image_of_injOn (hg S hs)]
  rfl

lemma cut_cut {T S : Finset I} (h : T ⊆ S) (x : W) :
    cut T (cut S x) = cut T x :=
  cut_eq.mpr fun i hi => by simp [cut,h hi]

lemma marginal {C : Finset W} (hg : good C) {S T : Finset I}
    (hs : S.card = 4) (ht : T ⊆ S) (x : W) :
    ((holes C S).filter (fun y => cut T y = cut T x)).card =
    10^(4-T.card) - (C.filter (fun y => cut T y = cut T x)).card := by
  let D := C.filter (fun y => cut T y = cut T x)
  have he (y : W) : y ∈ box (S \ T) (cut T x) ↔ y ∈ box S 0 ∧ cut T y = cut T x := by
    rw [box_mem,box_mem,cut_eq]
    constructor
    · intro h
      constructor
      · intro i hi
        have hni : i ∉ T := fun h => hi (ht h)
        simpa [cut,hni] using h i (by simp [hi])
      · intro i hi
        simpa [cut,hi] using h i (by simp [hi])
    · rintro ⟨ha,hb⟩ i hi
      by_cases h : i ∈ T
      · simp [cut,h,hb i h]
      · have ho : i ∉ S := fun hs' => hi (mem_sdiff.mpr ⟨hs',h⟩)
        simp [cut,h,ha i ho]
  have sub : D.image (cut S) ⊆ box (S \ T) (cut T x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (he _).mpr ⟨cut_box z S,(cut_cut ht z).trans (mem_filter.mp hz).2⟩
  have heq : (holes C S).filter (fun y => cut T y = cut T x) =
      box (S \ T) (cut T x) \ D.image (cut S) := by
    have him : D.image (cut S) = (C.image (cut S)).filter (fun y => cut T y = cut T x) := by
      rw [filter_image]
      simp only [D,cut_cut ht]
    ext y
    simp only [holes,mem_filter,mem_sdiff,he,him]
    tauto
  rw [heq,card_sdiff_of_subset sub,box_card,card_sdiff_of_subset ht,hs,
    card_image_of_injOn ((hg S hs).mono (show (D : Set W) ⊆ C from filter_subset _ _))]

lemma migrate {C : Finset W} (hg : good C) {S T U : Finset I}
    (hs : S.card = 4) (ht : T.card = 4) (hus : U ⊆ S) (hut : U ⊆ T)
    {x : W} (hx : x ∈ holes C S) :
    ∃ y ∈ holes C T, ∀ i ∈ U, y i = x i := by
  have hh : 0 < ((holes C S).filter (fun y => cut U y = cut U x)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [marginal hg hs hus,← marginal hg ht hut] at hh
  obtain ⟨y,hy⟩ := card_pos.mp hh
  exact ⟨y,(mem_filter.mp hy).1,cut_eq.mp (mem_filter.mp hy).2⟩

lemma one_fiber {C : Finset W} (hg : good C) {S : Finset I}
    (hs : S.card = 4) (hc : 9997 ≤ C.card) (hu : C.card < 10000) :
    ∃ j ∈ S, ∃ a : A, ((holes C S).filter (fun y => y j = a)).card = 1 := by
  let H := holes C S
  have he : H.card = 10000 - C.card := hole_card hg hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
  by_cases h : H.card = 1
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
    refine ⟨j,hj,x j,?_⟩
    have := card_filter_le H (fun y => y j = x j)
    have : 0 < (H.filter (fun y => y j = x j)).card := card_pos.mpr ⟨x,by simp [hx]⟩
    change (H.filter _).card = 1
    omega
  obtain ⟨u,hu',v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  have diff : ∃ j ∈ S, u j ≠ v j := by
    by_contra! hsame
    apply huv
    funext j
    by_cases hj : j ∈ S
    · exact hsame j hj
    · exact (box_mem.mp (mem_sdiff.mp hu').1 j hj).trans
        (box_mem.mp (mem_sdiff.mp hv).1 j hj).symm
  obtain ⟨j,hj,hne⟩ := diff
  let P := H.filter (fun y => y j = u j)
  let Q := H.filter (fun y => y j = v j)
  have hp : 0 < P.card := card_pos.mpr ⟨u,by simp [P,hu']⟩
  have hq : 0 < Q.card := card_pos.mpr ⟨v,by simp [Q,hv]⟩
  have hd : Disjoint P Q := disjoint_left.mpr fun _ hy hz =>
    hne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  have hk := card_le_card (show P ∪ Q ⊆ H from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd] at hk
  by_cases h1 : P.card = 1
  · exact ⟨j,hj,u j,h1⟩
  · exact ⟨j,hj,v j,show Q.card = 1 by omega⟩

lemma select_four (U : Finset I) (h : U.card ≤ 4) :
    ∃ S : Finset I, U ⊆ S ∧ S.card = 4 := by
  obtain ⟨S,hS,_,he⟩ := exists_subsuperset_card_eq (subset_univ U) h (by decide)
  exact ⟨S,hS,he⟩

lemma through {C : Finset W} (hg : good C) (hc : 9997 ≤ C.card)
    (hu : C.card < 10000) :
    ∃ (j : I) (x : W), ∀ S : Finset I, S.card = 4 → j ∈ S →
      (holes C S).filter (fun y => y j = x j) = {cut S x} := by
  obtain ⟨T,_,ht⟩ := select_four ∅ (by simp)
  obtain ⟨j,hj,a,ha⟩ := one_fiber hg ht hc hu
  have hsingle (S : Finset I) (hs : S.card = 4) (hjs : j ∈ S) :
      ∃ y : W, (holes C S).filter (fun y => y j = a) = {y} := by
    let z : W := fun _ => a
    have him (D : Finset W) :
        D.filter (fun y => y j = a) = D.filter (fun y => cut {j} y = cut {j} z) := by
      apply filter_congr
      intro y _
      simp [cut_eq,z]
    rw [him,marginal hg ht (singleton_subset_iff.mpr hj)] at ha
    apply card_eq_one.mp
    rw [him,marginal hg hs (singleton_subset_iff.mpr hjs)]
    exact ha
  have coordinate (i : I) : ∃ b : A, ∀ S : Finset I, S.card = 4 → j ∈ S → i ∈ S →
      ∀ y ∈ holes C S, y j = a → y i = b := by
    obtain ⟨U,hu',hu4⟩ := select_four {j,i} (by
      have := Finset.card_insert_le j ({i} : Finset I)
      simp only [card_singleton] at this
      omega)
    have hju := hu' (show j ∈ ({j,i} : Finset I) by simp)
    obtain ⟨v,hv⟩ := hsingle U hu4 hju
    refine ⟨v i,?_⟩
    intro S hs hjs his y hy hyj
    obtain ⟨w,hw,he⟩ := migrate hg hs hu4
      (show ({j,i} : Finset I) ⊆ S from insert_subset hjs (singleton_subset_iff.mpr his)) hu' hy
    have hwa := (he j (by simp)).trans hyj
    have hwv : w = v := eq_of_mem_singleton (hv ▸ (mem_filter.mpr ⟨hw,hwa⟩ :
        w ∈ (holes C U).filter (fun y => y j = a)))
    rw [← hwv]
    exact (he i (by simp)).symm
  choose x hx using coordinate
  have agree (S : Finset I) (hs : S.card = 4) (hjs : j ∈ S) :
      (holes C S).filter (fun y => y j = a) = {cut S x} := by
    obtain ⟨v,hv⟩ := hsingle S hs hjs
    have hm : v ∈ (holes C S).filter (fun y => y j = a) := by rw [hv]; simp
    obtain ⟨hv',hva⟩ := mem_filter.mp hm
    have he : v = cut S x := by
      funext i
      by_cases hi : i ∈ S
      · rw [cut,if_pos hi]
        exact hx i S hs hjs hi v hv' hva
      · rw [cut,if_neg hi]
        exact box_mem.mp (mem_sdiff.mp hv').1 i hi
    rw [hv,he]
  have hxa : x j = a := by
    have hm : cut T x ∈ (holes C T).filter (fun y => y j = a) := by
      rw [agree T ht hj]
      simp
    simpa [cut,hj] using (mem_filter.mp hm).2
  exact ⟨j,x,fun S hs hjs => by rw [hxa]; exact agree S hs hjs⟩

lemma every_cut {C : Finset W} (hg : good C) (hc : 9997 ≤ C.card)
    {j : I} {x : W} (h : ∀ S : Finset I, S.card = 4 → j ∈ S →
      (holes C S).filter (fun y => y j = x j) = {cut S x})
    (S : Finset I) (hs : S.card = 4) : cut S x ∈ holes C S := by
  by_contra hab
  have he (i : I) (hi : i ∈ S) : ∃ y ∈ holes C S, ∀ k ∈ S, k ≠ i → y k = x k := by
    obtain ⟨T,ht,ht4⟩ := select_four (insert j (S.erase i)) (by
      have := Finset.card_insert_le j (S.erase i)
      rw [card_erase_of_mem hi,hs] at this
      omega)
    have hjt := ht (mem_insert_self j _)
    have hut : S.erase i ⊆ T := fun _ h => ht (mem_insert_of_mem h)
    have hx : cut T x ∈ holes C T := by
      have hy : cut T x ∈ (holes C T).filter (fun y => y j = x j) := by
        rw [h T ht4 hjt]
        simp
      exact (mem_filter.mp hy).1
    obtain ⟨y,hy,hg'⟩ := migrate hg ht4 hs hut (erase_subset i S) hx
    refine ⟨y,hy,?_⟩
    intro k hk hki
    have hu := mem_erase.mpr ⟨hki,hk⟩
    simpa [cut,hut hu] using hg' k hu
  choose! f hf hmatch using he
  have hdiff (i : I) (hi : i ∈ S) : f i i ≠ x i := by
    intro heq
    apply hab
    have he' : cut S x = f i := by
      funext k
      by_cases hk : k ∈ S
      · rw [cut,if_pos hk]
        by_cases hki : k = i
        · subst k; exact heq.symm
        · exact (hmatch i hi k hk hki).symm
      · rw [cut,if_neg hk]
        exact (box_mem.mp (mem_sdiff.mp (hf i hi)).1 k hk).symm
    rw [he']
    exact hf i hi
  have hinj : Set.InjOn f S := by
    intro i hi k hk heq
    by_contra hne
    exact hdiff i hi ((congrFun heq i).trans (hmatch k hk i hi hne))
  have hl := Finset.card_le_card_of_injOn f (show Set.MapsTo f S (holes C S) from
    fun _ hi => hf _ hi) hinj
  rw [hs,hole_card hg hs] at hl
  omega

lemma forced {C : Finset W} (hg : good C) (hc : 9997 ≤ C.card)
    (hu : C.card < 10000) :
    ∃ x : W, x ∉ C ∧ good (insert x C) ∧
      ∀ D : Finset W, C ⊆ D → D.card = 10000 → good D → x ∈ D := by
  obtain ⟨j,x,h⟩ := through hg hc hu
  have hf (S : Finset I) (hs : S.card = 4) : cut S x ∉ C.image (cut S) :=
    (mem_sdiff.mp (every_cut hg hc h S hs)).2
  obtain ⟨T,_,ht⟩ := select_four ∅ (by simp)
  refine ⟨x,fun hx => hf T ht (mem_image_of_mem _ hx),?_,?_⟩
  · intro S hs a ha b hb he
    rcases mem_insert.mp ha with rfl | haC <;> rcases mem_insert.mp hb with rfl | hbC
    · rfl
    · exact False.elim (hf S hs (mem_image.mpr ⟨_,hbC,he.symm⟩))
    · exact False.elim (hf S hs (mem_image.mpr ⟨_,haC,he⟩))
    · exact hg S hs haC hbC he
  · intro D hsub hd hdg
    obtain ⟨U,hju,hu4⟩ := select_four {j} (by simp)
    have hj := hju (mem_singleton_self j)
    have he : holes D U = ∅ := card_eq_zero.mp (by rw [hole_card hdg hu4,hd])
    have him : cut U x ∈ D.image (cut U) := by
      by_contra hn
      have hh : cut U x ∈ holes D U := mem_sdiff.mpr ⟨cut_box x U,hn⟩
      simp [he] at hh
    obtain ⟨y,hy,hyx⟩ := mem_image.mp him
    have hyc : y ∉ C := fun hy' => hf U hu4 (mem_image.mpr ⟨y,hy',hyx⟩)
    have hyj := cut_eq.mp hyx j hj
    have heq : y = x := by
      funext i
      obtain ⟨S,hS,hs⟩ := select_four {j,i} (by
        have := Finset.card_insert_le j ({i} : Finset I)
        simp only [card_singleton] at this
        omega)
      have hjs := hS (show j ∈ ({j,i} : Finset I) by simp)
      have his := hS (show i ∈ ({j,i} : Finset I) by simp)
      have hyh : cut S y ∈ holes C S := by
        refine mem_sdiff.mpr ⟨cut_box y S,?_⟩
        intro hin
        obtain ⟨z,hz,hzy⟩ := mem_image.mp hin
        exact hyc ((hdg S hs (hsub hz) hy hzy) ▸ hz)
      have hyy : cut S y ∈ (holes C S).filter (fun w => w j = x j) :=
        mem_filter.mpr ⟨hyh,by simp [cut,hjs,hyj]⟩
      rw [h S hs hjs] at hyy
      exact cut_eq.mp (mem_singleton.mp hyy) i his
    exact heq ▸ hy

theorem complete {C : Finset W} (hg : good C) (hc : 9997 ≤ C.card)
    (hu : C.card ≤ 10000) :
    ∃! D : Finset W, C ⊆ D ∧ D.card = 10000 ∧ good D := by
  by_cases he : C.card = 10000
  · refine ⟨C,⟨Subset.rfl,he,hg⟩,?_⟩
    rintro D ⟨hs,hd,_⟩
    exact (eq_of_subset_of_card_le hs (by omega)).symm
  obtain ⟨x,hx,hgx,hforce⟩ := forced hg hc (by omega)
  have he' := card_insert_of_notMem hx
  obtain ⟨D,⟨hs,hd,hdg⟩,huniq⟩ := complete hgx (by omega) (by omega)
  refine ⟨D,⟨(subset_insert _ _).trans hs,hd,hdg⟩,?_⟩
  rintro E ⟨hce,he,heg⟩
  exact huniq E ⟨insert_subset (hforce E hce he heg) hce,he,heg⟩
termination_by 10000 - C.card
decreasing_by omega

lemma good_iff (C : Finset W) : good C ↔
    ∀ S : Finset I, S.card = 4 → ∀ x ∈ C, ∀ y ∈ C, (∀ i ∈ S, x i = y i) → x = y := by
  constructor
  · intro h S hs x hx y hy he
    exact h S hs hx hy (cut_eq.mpr he)
  · intro h S hs x hx y hy he
    exact h S hs x hx y hy (cut_eq.mp he)

end MissingFour

open MissingFour in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_10_open_R2_H1_R1.H1 := by
  intro C hc hu hg
  simpa only [good_iff] using complete ((good_iff C).mpr hg) hc hu
