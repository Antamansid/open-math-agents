import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1
import Mathlib
open Finset Matrix
namespace Punctured
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : ℕ}

def rows (M : Matrix I I ℝ) (k : ℕ) (x : I) : Prop :=
  (∀ i, ∃ v, 0 < M i v) ∧ ∀ s : Finset I,
    (∀ i ∈ s, ∀ j ∈ s, ∀ v, 0 < M i v → 0 < M j v → i = j) →
    s.card ≤ k ∧ (s.card = k → ∃ i ∈ s, 0 < M i x)


def short (M : Matrix I I ℝ) (k : ℕ) : Prop :=
  ∃ t, t ≤ k ∧ 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
    ∀ i, 0 < M (c i) (c (finRotate t i))

def ball (M : Matrix I I ℝ) (x : I) (d : ℕ) (v : I) : Prop :=
  v ≠ x ∧ ∃ j, j ≤ d ∧ ∃ p : ℕ → I, p 0 = x ∧ p j = v ∧ ∀ i < j, 0 < M (p i) (p (i+1))

def cyclic (M : Matrix I I ℝ) (P : I → Prop) : Prop :=
  ∃ t, 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
    ∀ i, P (c i) ∧ 0 < M (c i) (c (finRotate t i))

omit [Fintype I] [Nonempty I] [DecidableEq I] in
lemma orbit {M : Matrix I I ℝ} (hd : ∀ i, M i i = 0)
    (f : I → I) (y : I) (hy : y ∈ Function.periodicPts f)
    (P : I → Prop) (h : ∀ i : ℕ, P (f^[i] y) ∧ 0 < M (f^[i] y) (f (f^[i] y))) :
    let t := Function.minimalPeriod f y
    2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
      ∀ i, P (c i) ∧ 0 < M (c i) (c (finRotate t i)) := by
  let t := Function.minimalPeriod f y
  have hp : 0 < t := Function.minimalPeriod_pos_of_mem_periodicPts hy
  have ht : 2 ≤ t := by
    by_contra! hsmall
    have ht1 : Function.minimalPeriod f y = 1 := by change t = 1; omega
    have hfy : f y = y := Function.minimalPeriod_eq_one_iff_isFixedPt.mp ht1
    have h0 := (h 0).2
    simp [hfy,hd] at h0
  let c (i : Fin t) := f^[i.val] y
  refine ⟨ht,c,?_,?_⟩
  · intro a b hab
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab)
  · intro i
    have : NeZero t := ⟨by omega⟩
    have hnext : (finRotate t i : ℕ) = (i.val + 1) % t := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    dsimp [c]
    rw [hnext, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    exact h _

lemma ranking (M : Matrix I I ℝ) (P : I → Prop)
    (hd : ∀ i, M i i = 0) (hn : ¬cyclic M P) :
    ∃ r : I → ℕ, ∀ i j, P i → P j → 0 < M i j → r i < r j := by
  classical
  have sink (s : Finset I) (hs : ∀ i ∈ s, P i) (hne : s.Nonempty) :
      ∃ i ∈ s, ∀ j ∈ s, M i j ≤ 0 := by
    by_contra! h
    have hex (i : I) : ∃ j, i ∈ s → j ∈ s ∧ 0 < M i j := by
      by_cases hi : i ∈ s
      · obtain ⟨j,hj,hij⟩ := h i hi
        exact ⟨j,fun _ => ⟨hj,hij⟩⟩
      · exact ⟨i,fun h => (hi h).elim⟩
    choose f hf using hex
    obtain ⟨x,hx⟩ := hne
    have stay (n : ℕ) : f^[n] x ∈ s := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
    obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (f^[·] x)
    have rep (a b : ℕ) (hab : a < b) (he : f^[a] x = f^[b] x) :
        f^[a] x ∈ Function.periodicPts f := by
      apply Function.mk_mem_periodicPts (show 0 < b-a by omega)
      change f^[b-a] (f^[a] x) = f^[a] x
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hab.le,he]
    obtain ⟨d,hp⟩ : ∃ d : ℕ, f^[d] x ∈ Function.periodicPts f := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨_,rep a b h he⟩
      · exact ⟨_,rep b a h he.symm⟩
    apply hn
    refine ⟨_,orbit hd f (f^[d] x) hp P ?_⟩
    intro i
    rw [← Function.iterate_add_apply]
    exact ⟨hs _ (stay _),(hf _ (stay _)).2⟩
  have aux (s : Finset I) (hs : ∀ i ∈ s, P i) :
      ∃ r : I → ℕ, ∀ i ∈ s, ∀ j ∈ s, 0 < M i j → r i < r j := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : s.Nonempty
      · obtain ⟨x,hx,hstop⟩ := sink s hs h
        obtain ⟨r,hr⟩ := ih (s.erase x) (erase_ssubset hx)
          (fun i hi => hs i (mem_of_mem_erase hi))
        obtain ⟨z,_,hz⟩ := exists_max_image univ r univ_nonempty
        refine ⟨fun i => if i = x then r z + 1 else r i,?_⟩
        intro i hi j hj hij
        have hne : i ≠ x := by intro e; subst i; exact (not_lt.mpr (hstop j hj)) hij
        simp only [if_neg hne]
        split
        · exact Nat.lt_succ_of_le (hz _ (mem_univ i))
        · next hne' => exact hr i (mem_erase.mpr ⟨hne,hi⟩) j (mem_erase.mpr ⟨hne',hj⟩) hij
      · exact ⟨fun _ => 0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨r,hr⟩ := aux (univ.filter P) (fun i hi => (mem_filter.mp hi).2)
  exact ⟨r,fun i j hi hj => hr i (by simp [hi]) j (by simp [hj])⟩

theorem greedy (M : Matrix I I ℝ) (k : ℕ) (hd : ∀ i, M i i = 0)
    (z : I) (hrow : rows M k z) (hn : ¬ short M k)
    (x : I) (d : ℕ) (hd' : d = k ∨ (d+1 = k ∧ x = z)) :
    cyclic M (ball M x d) := by
  classical
  by_contra hacy
  obtain ⟨r,hr⟩ := ranking M (ball M x d) hd hacy
  have hex (i : I) : ∃ v, 0 < M i v ∧ (0 < M i x → v = x) ∧
      (M i x ≤ 0 → ∀ u, 0 < M i u → r u ≤ r v) := by
    by_cases h : 0 < M i x
    · exact ⟨x,h,fun _ => rfl,fun hh => (not_lt.mpr hh h).elim⟩
    obtain ⟨w,hw⟩ := hrow.1 i
    obtain ⟨v,hv,hm⟩ := exists_max_image (univ.filter fun u => 0 < M i u) r
      ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
    exact ⟨v,(mem_filter.mp hv).2,fun h' => (h h').elim,
      fun _ u hu => hm u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩
  choose f hf using hex
  let p := fun i : ℕ => f^[i] x
  have step (i : ℕ) : p (i+1) = f (p i) := Function.iterate_succ_apply' f i x
  have edge (i : ℕ) : 0 < M (p i) (p (i+1)) := by rw [step]; exact (hf _).1
  have no (i : ℕ) (hi : 0 < i) (hi' : i ≤ k) : p i ≠ x := by
    intro he
    have hp : Function.IsPeriodicPt f i x := he
    have hmem : x ∈ Function.periodicPts f := Function.mk_mem_periodicPts hi hp
    obtain ⟨h2,c,hc,hc'⟩ := orbit hd f x hmem (fun _ => True) (fun _ => ⟨trivial,(hf _).1⟩)
    exact hn ⟨_,(Function.IsPeriodicPt.minimalPeriod_le hi hp).trans hi',h2,c,hc,fun i => (hc' i).2⟩
  have back (i : ℕ) (hi : i < k) : M (p i) x ≤ 0 := by
    by_contra! h
    exact no (i+1) (by omega) hi ((step i).trans ((hf _).2.1 h))
  have mem (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : ball M x d (p i) :=
    ⟨no i hi (by omega),i,hi',p,rfl,rfl,fun j _ => edge j⟩
  have grow (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ d) : r (p i) ≤ r (p j) := by
    induction hij with
    | refl => exact le_rfl
    | @step j h ih =>
      exact le_trans (ih (by omega)) (hr _ _ (mem j (hi.trans_le h) (Nat.le_of_succ_le hj))
        (mem (j+1) (Nat.succ_pos _) hj) (edge j)).le
  have dis (i j : ℕ) (hij : i < j) (hj : j ≤ d) (v : I)
      (hi : 0 < M (p i) v) (hv : 0 < M (p j) v) : False := by
    have hb := back i (by omega)
    have hne : v ≠ x := fun e => by subst v; exact not_lt.mpr hb hi
    have hv' : ball M x d v := by
      let q := fun t => if t = i+1 then v else p t
      refine ⟨hne,i+1,by omega,q,by simp [q,p],by simp [q],?_⟩
      intro t ht
      by_cases he : t = i
      · subst t
        simpa [q] using hi
      · simpa [q,show t ≠ i+1 by omega,he] using edge t
    have ht := hr _ _ (mem j (by omega) hj) hv' hv
    have hl := grow (i+1) j (by omega) hij hj
    rw [step] at hl
    exact (not_lt.mpr ((hf _).2.2 hb v hi)) (hl.trans_lt ht)
  let s := (range (d+1)).image p
  have uniq (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (v : I)
      (hiv : 0 < M (p i) v) (hjv : 0 < M (p j) v) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (dis i j h hj v hiv hjv).elim
    · exact h
    · exact (dis j i h hi v hjv hiv).elim
  have card : s.card = d+1 := by
    unfold s
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    obtain ⟨v,hv⟩ := hrow.1 (p i)
    exact uniq i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
      v hv (he ▸ hv)
  have hs := hrow.2 s (by
    intro u hu v hv y hy hy'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact congrArg p (uniq i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) y hy hy'))
  rcases hd' with h|⟨h,rfl⟩
  · have := hs.1
    omega
  · obtain ⟨u,hu,he⟩ := hs.2 (by omega)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact not_lt.mpr (back i ((mem_range.mp hi).trans_eq h)) he

end Punctured

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H2_R1.H2 := fun _ _ _ _ k M => Punctured.greedy M k
