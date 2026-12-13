import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3
import Mathlib
/-! An integer dual certificate for sorting completion costs.
For an independent seed and a disjoint independent candidate set,
the cheapest completion is exactly determined by the neighborhood
degree histogram. Inspired by @horobeanu, desk note 858132. -/
namespace PoolSort
open Finset
open scoped Classical

variable {V : Type} {B : Finset V} {w : V → ℕ} {r : ℕ}

theorem cutoff (size : r ≤ B.card) (w : V → ℕ) :
    ∃ t : ℕ, (t=0 ∨ ∃ v ∈ B, w v=t) ∧
      (B.filter fun v => w v < t).card ≤ r ∧ r ≤ (B.filter fun v => w v ≤ t).card := by
  by_cases z : r=0
  · exact ⟨0,.inl rfl,by simp [z]⟩
  have ex : ∃ t : ℕ, r ≤ (B.filter fun v => w v ≤ t).card := by
    refine ⟨B.sup w,?_⟩
    rwa [filter_true_of_mem (fun v hv => le_sup (f:=w) hv)]
  let t := Nat.find ex
  have ge : r ≤ (B.filter fun v => w v ≤ t).card := Nat.find_spec ex
  have lt : (B.filter fun v => w v < t).card < r := by
    by_cases h : t=0
    · simp [h];omega
    have d := Nat.find_min ex (show t-1<t by omega)
    rw [show (B.filter fun v => w v < t)=(B.filter fun v => w v ≤ t-1)
      by ext; simp;omega]
    exact lt_of_not_ge d
  refine ⟨t,Or.inr ?_,lt.le,ge⟩
  by_contra! h
  have sub : (B.filter fun v => w v ≤ t) ⊆ B.filter fun v => w v < t := by
    intro v hv
    obtain ⟨m,l⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m,lt_of_le_of_ne l (h v m)⟩
  exact lt.not_ge (ge.trans (card_le_card sub))

theorem tight (size : r ≤ B.card) (w : V → ℕ) :
    ∃ t : ℕ, (t=0 ∨ ∃ v ∈ B, w v=t) ∧
      ∃ J ⊆ B, J.card=r ∧ (∑ v ∈ J, w v)+(∑ v ∈ B, (t-w v)) = r*t := by
  obtain ⟨t,h,lo,hi⟩ := cutoff size w
  have sub : (B.filter fun v => w v < t) ⊆ B.filter fun v => w v ≤ t :=
    fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.le⟩
  obtain ⟨J,a,b,c⟩ := exists_subsuperset_card_eq sub lo hi
  have jb := b.trans (filter_subset _ _)
  refine ⟨t,h,J,jb,c,?_⟩
  have eq : ∑ v ∈ J, (t-w v) = ∑ v ∈ B, (t-w v) := by
    apply sum_subset jb
    intro v hv no
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun lt => no (a (mem_filter.mpr ⟨hv,lt⟩)))
  rw [← eq,← sum_add_distrib]
  calc
    _ = ∑ _v ∈ J, t := sum_congr rfl fun v hv =>
      Nat.add_sub_of_le (mem_filter.mp (b hv)).2
    _ = r*t := by simp [c]

theorem dual (size : r ≤ B.card) (w : V → ℕ) (u v : ℕ) :
    (∃ J ⊆ B, J.card=r ∧ u * (∑ x ∈ J, w x) ≤ v) ↔
      ∀ t : ℕ, (t=0 ∨ ∃ x ∈ B, w x=t) →
        u*(r*t) ≤ v+u*(∑ x ∈ B, (t-w x)) := by
  constructor
  · rintro ⟨J,sub,card,bud⟩ t _
    have le : r*t ≤ (∑ x ∈ J, w x)+(∑ x ∈ B, (t-w x)) := by
      calc
        _ = ∑ _x ∈ J,t := by simp [card]
        _ ≤ ∑ x ∈ J,(w x + (t-w x)) := sum_le_sum (fun x _ => by omega)
        _ ≤ _ := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left (sum_le_sum_of_subset sub) _
    have h := Nat.mul_le_mul_left u le
    rw [Nat.mul_add] at h
    omega
  · intro test
    obtain ⟨t,h,J,sub,card,eq⟩ := tight size w
    have ht := test t h
    rw [← eq,Nat.mul_add] at ht
    exact ⟨J,sub,card,by omega⟩

open OMA.R_Erdos128_erdos_128_R3 (two_mul_induce_edgeSet_ncard sum_adj_union_indep)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem within {J : Finset V} (x : V) (hx : x ∈ J) :
    (J.filter (G.Adj x)).card ≤ J.card-1 := by
  have sub : J.filter (G.Adj x) ⊆ J.erase x := by
      intro y h
      obtain ⟨m,e⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨e.ne.symm,m⟩
  simpa [card_erase_of_mem hx] using card_le_card sub

theorem capped {A J : Finset V} (sub : J ⊆ B) (size : J.card=r) (dis : Disjoint A B)
    (ind : G.IsIndepSet (A : Set V)) :
    2*(G.induce ((A ∪ J : Finset V) : Set V)).edgeSet.ncard ≤
    ∑ x ∈ J, (2*(A.filter (G.Adj x)).card + min (r-1) (B.filter (G.Adj x)).card) := by
  have hd : Disjoint A J := dis.mono_right sub
  have ix : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy e => ind hx hy e.ne e
  rw [two_mul_induce_edgeSet_ncard,sum_adj_union_indep G hd ix,sum_add_distrib,← mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro x hx
  exact le_min (by rw [← size];exact within x hx) (card_le_card (filter_subset_filter _ sub))


theorem finish [Fintype V] {A : Finset V} (dis : Disjoint A B)
    (ind : G.IsIndepSet (A : Set V)) (size : r ≤ B.card)
    (enough : Fintype.card V ≤ 2*(A.card+r)+1)
    (test : let w := fun x => 2*(A.filter (G.Adj x)).card + min (r-1) (B.filter (G.Adj x)).card
    ∀ t : ℕ, (t=0 ∨ ∃ x ∈ B, w x=t) →
      25*(r*t) ≤ Fintype.card V ^ 2 + 25*(∑ x ∈ B, (t-w x))) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let w := fun x => 2*(A.filter (G.Adj x)).card + min (r-1) (B.filter (G.Adj x)).card
  obtain ⟨J,sub,j,bud⟩ := (dual size w 25 (Fintype.card V ^ 2)).mpr test
  refine ⟨((A ∪ J : Finset V) : Set V),?_,?_⟩
  · rw [Set.ncard_coe_finset,card_union_of_disjoint (dis.mono_right sub),j]
    exact enough
  · have le : 2*(G.induce ((A ∪ J : Finset V) : Set V)).edgeSet.ncard ≤
        ∑ x ∈ J, w x := capped sub j dis ind
    omega

end PoolSort

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R3.H1 := by
  intro V _ G _ A B r dis ind size enough test
  exact PoolSort.finish dis ind size enough test

