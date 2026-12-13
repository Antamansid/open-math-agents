import OMAReductions.R_arxiv_2204_04299_R1_H2_R1

/-! A cyclic schedule with a spare round. The sum of the degrees makes
the high group even. Relabel the vertices so that this group is a
union of pairs in that round. The complete rounds serve every k. -/

open Finset SimpleGraph
open scoped Classical

namespace Schedule

def mate {m : ℕ} (a : ZMod m) : Option (ZMod m) → Option (ZMod m)
  | none => some a
  | some x => if x = a then none else some (2*a-x)

theorem swap_twice {m : ℕ} (a : ZMod m) (x : Option (ZMod m)) :
    mate a (mate a x) = x := by
  cases x with
  | none => simp [mate]
  | some x =>
    by_cases h : x=a
    · simp [mate,h]
    have ne : 2*a-x ≠ a := fun e => h (by linear_combination -e)
    simp [mate,h,ne]

theorem fixed_free {m : ℕ} (unit : IsUnit (2:ZMod m)) (a : ZMod m) (x : Option (ZMod m)) :
    mate a x ≠ x := by
  cases x with
  | none => simp [mate]
  | some x =>
    rw [mate]
    split
    · simp
    next h =>
      intro e
      have g := Option.some.inj e
      exact h (unit.mul_left_cancel (by linear_combination -g))

theorem separate {m : ℕ} (unit : IsUnit (2:ZMod m)) (x : Option (ZMod m)) :
    Function.Injective (fun a => mate a x) := by
  intro a b e
  cases x with
  | none => exact Option.some.inj e
  | some x =>
    change mate a (some x) = mate b (some x) at e
    rw [mate,mate] at e
    split_ifs at e with u v
    · exact u.symm.trans v
    · exact unit.mul_left_cancel (sub_left_inj.mp (Option.some.inj e))

theorem stable {n : ℕ} (P : Fin n → Fin n) (inv : ∀ x, P (P x) = x)
    (free : ∀ x, P x ≠ x) (t : ℕ) (bound : t+t ≤ n) :
    ∃ B : Finset (Fin n), B.card = t+t ∧ ∀ x ∈ B, P x ∈ B := by
  induction t with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨B,hb,cl⟩ := ih (by omega)
    obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < (univ : Finset (Fin n)).card by simp;omega)
    have out' : P x ∉ B := fun h => out (inv x ▸ cl _ h)
    refine ⟨insert (P x) (insert x B),?_,?_⟩
    · rw [card_insert_of_notMem (by simp [free x,out']),card_insert_of_notMem out,hb];omega
    intro w h
    simp only [mem_insert] at h ⊢
    rcases h with rfl|rfl|r
    · exact Or.inr (Or.inl (inv _))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (cl _ r))

theorem place {n : ℕ} (P : Fin n → Fin n) (inv : ∀ x, P (P x) = x)
    (free : ∀ x, P x ≠ x) (A : Finset (Fin n)) (even : Even A.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ v ∈ A, e.symm (P (e v)) ∈ A := by
  obtain ⟨t,ht⟩ := even
  obtain ⟨B,hb,cl⟩ := stable P inv free t (by rw [← ht];simpa using A.card_le_univ)
  let f : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq (ht.trans hb.symm)
  let e := f.extendSubtype
  refine ⟨e,fun v hv => ?_⟩
  have he : e v ∈ B := f.extendSubtype_mem v hv
  obtain ⟨u,hu⟩ := f.surjective ⟨P (e v),cl _ he⟩
  have g : e u.val = P (e v) := by
    unfold e
    rw [Equiv.extendSubtype_apply_of_mem f _ u.property]
    exact congrArg Subtype.val hu
  rw [← g,e.symm_apply_apply]
  exact u.property

set_option maxHeartbeats 600000 in
theorem realize {n : ℕ} (even : Even n) (two : 2 ≤ n) (d : Fin n → ℕ)
    (F : SimpleGraph (Fin n)) (deg : ∀ i, (F.neighborSet i).ncard = d i)
    (spread : ∀ i j, d i ≤ d j + 1) :
    ∃ G : SimpleGraph (Fin n), (∀ i, (G.neighborSet i).ncard = d i) ∧
      ∀ k : ℕ, (∀ v, k ≤ d v) → ∃ M : Fin k → SimpleGraph (Fin n),
        (∀ i, M i ≤ G ∧ ∀ v, ∃! w, (M i).Adj v w) ∧ Pairwise fun i j => Disjoint (M i) (M j) := by
  classical
  have gd (v : Fin n) : F.degree v = d v := by
    rw [← F.card_neighborSet_eq_degree]
    rw [Set.fintypeCard_eq_ncard,deg]
  have cap (v : Fin n) : d v ≤ n-1 := by
    have q := degree_lt_card_verts (G:=F) v
    rw [gd,Fintype.card_fin] at q
    omega
  obtain ⟨v,_,min⟩ := exists_min_image (univ:Finset (Fin n)) d ⟨⟨0,by omega⟩,mem_univ _⟩
  let a := d v
  have lo (i : Fin n) : a ≤ d i := min _ (mem_univ _)
  let A := univ.filter fun i => a < d i
  have ea : Even A.card := by
    have sums : ∑ i, d i = n*a + A.card := by
      calc
        _ = ∑ i, (a + if a < d i then 1 else 0) := by
          apply sum_congr rfl
          intro i _
          have l := lo i
          have r : d i ≤ a+1 := spread i v
          split <;> omega
        _ = _ := by rw [sum_add_distrib,← card_filter];simp [A]
    have s := F.sum_degrees_eq_twice_card_edges
    simp_rw [gd] at s
    rw [s] at sums
    obtain ⟨j,hj⟩ := even
    have mul : n*a=j*a+j*a := by rw [hj,add_mul]
    exact Nat.even_iff.mpr (by omega)
  let m := n-1
  have mp : 0 < m := by unfold m;omega
  let _ : NeZero m := ⟨mp.ne'⟩
  have unit : IsUnit (2:ZMod m) := by
    have co : Nat.Coprime 2 m := Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr (by unfold m;have := Nat.even_iff.mp even;omega))
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr co
  let L : Fin n ≃ Option (ZMod m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option,ZMod.card];unfold m;omega)
  let P (i : ℕ) (u : Fin n) := L.symm (mate (i:ZMod m) (L u))
  have inv (i : ℕ) (u : Fin n) : P i (P i u) = u := by simp [P,swap_twice]
  have free (i : ℕ) (u : Fin n) : P i u ≠ u := by
    intro eq
    exact fixed_free unit (i:ZMod m) (L u) (by simpa [P] using congrArg L eq)
  obtain ⟨e,good⟩ := place (P a) (inv a) (free a) A ea
  let T (i : ℕ) (u : Fin n) := e.symm (P i (e u))
  have tt (i : ℕ) (u : Fin n) : T i (T i u) = u := by simp [T,inv]
  have ff (i : ℕ) (u : Fin n) : T i u ≠ u := by
    intro eq
    exact free i (e u) (by simpa [T] using congrArg e eq)
  have different (u : Fin n) {i j : ℕ} (hi : i < d u) (hj : j < d u) (eq : T i u = T j u) :
      i = j := by
    have g : (i:ZMod m) = (j:ZMod m) :=
      separate unit (L (e u)) (L.symm.injective (e.symm.injective eq))
    have r := congrArg ZMod.val g
    rwa [ZMod.val_natCast_of_lt (hi.trans_le (cap u)),ZMod.val_natCast_of_lt (hj.trans_le (cap u))] at r
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u w => ∃ i : ℕ, i < d u ∧ T i u = w
      symm := ⟨by
        rintro u w ⟨i,hi,rfl⟩
        refine ⟨i,?_,tt i u⟩
        by_cases small : i < a
        · exact small.trans_le (lo _)
        have h : d u ≤ a+1 := spread u v
        have eq : i = a := by omega
        subst i
        exact (mem_filter.mp (good u (mem_filter.mpr ⟨mem_univ _,hi⟩))).2⟩
      loopless := ⟨by rintro u ⟨i,_,h⟩;exact ff i u h⟩ }
  refine ⟨G,?_,?_⟩
  · intro u
    let f : Fin (d u) → Fin n := fun i => T i.val u
    have inj : Function.Injective f := fun i j h => Fin.ext (different u i.isLt j.isLt h)
    have r : G.neighborSet u = Set.range f := by
      ext w
      change (∃ i : ℕ, i < d u ∧ T i u = w) ↔ _
      exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩
    rw [r,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  intro k hk
  let M (i : Fin k) : SimpleGraph (Fin n) :=
    { Adj := fun u w => T i.val u = w
      symm := ⟨by rintro u w rfl;exact tt _ _⟩
      loopless := ⟨ff i.val⟩ }
  refine ⟨M,?_,?_⟩
  · intro i
    exact ⟨fun u w hw => ⟨i,i.isLt.trans_le (hk u),hw⟩,
      fun u => ⟨T i.val u,rfl,fun _ e => Eq.symm e⟩⟩
  · intro i j ne
    apply SimpleGraph.disjoint_left.mpr
    intro u w a b
    exact ne (Fin.ext (different u (i.isLt.trans_le (hk u)) (j.isLt.trans_le (hk u))
      (Eq.trans a (Eq.symm b))))

end Schedule

theorem OMA.solution : OMA.R_arxiv_2204_04299_R1_H2_R1.H1 := by
  rintro n en two d ⟨G,hG⟩ spread
  exact Schedule.realize en two d G hG spread

