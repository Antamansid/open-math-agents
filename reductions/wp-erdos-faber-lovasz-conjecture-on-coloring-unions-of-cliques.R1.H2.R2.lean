import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

/-!
Color shared vertices with the sum of their extreme clique labels modulo k.
Linearity excludes collisions when incidence sets of size at least three
are intervals. Distinct large incidence sets that are pairwise disjoint
can always be made intervals by a suitable ordering of the cliques.
Credit to @dogaozden for the parent reduction and @yy5652-hash for the
shared-vertex extension in the desk notes.
-/

namespace CliqueIntervalColoring

open Finset

/-- Reflection in the endpoints preserves both an interval and a two-element set. If a
shared point is fixed by the reflection, its successor also belongs to the interval. -/
private theorem reflected_label {k : ℕ} (I : Finset (Fin k)) (hI : I.Nonempty)
    (hsize : 2 ≤ I.card) (i : Fin k) (hi : i ∈ I)
    (hinterval : 3 ≤ I.card → ∀ j : Fin k, I.min' hI ≤ j → j ≤ I.max' hI → j ∈ I) :
    ∃ j ∈ I, i.val+j.val = (I.min' hI).val+(I.max' hI).val ∧
      (j = i → ∃ t ∈ I, t.val = i.val+1) := by
  let l := I.min' hI
  let u := I.max' hI
  have hl : l ∈ I := I.min'_mem hI
  have hu : u ∈ I := I.max'_mem hI
  have hli : l.val ≤ i.val := I.min'_le _ hi
  have hiu : i.val ≤ u.val := I.le_max' _ hi
  have hlu : l.val < u.val := by
    by_contra! hne
    have H : I.card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb
      apply Fin.ext
      have hal : l.val ≤ a.val := I.min'_le _ ha
      have hau : a.val ≤ u.val := I.le_max' _ ha
      have hbl : l.val ≤ b.val := I.min'_le _ hb
      have hbu : b.val ≤ u.val := I.le_max' _ hb
      omega)
    omega
  let j : Fin k := ⟨l.val+u.val-i.val, (show l.val+u.val-i.val ≤ u.val by omega).trans_lt u.isLt⟩
  have hsum : i.val+j.val = l.val+u.val := by dsimp [j]; omega
  change ∃ j ∈ I, i.val+j.val = l.val+u.val ∧ (j=i → ∃ t ∈ I, t.val=i.val+1)
  by_cases h3 : 3 ≤ I.card
  · have hJ : j ∈ I := hinterval h3 j (show l.val ≤ j.val by dsimp [j]; omega)
      (show j.val ≤ u.val by dsimp [j]; omega)
    refine ⟨j,hJ,hsum,?_⟩
    intro he
    rw [he] at hsum
    have hnext : i.val+1 ≤ u.val := by omega
    let t : Fin k := ⟨i.val+1,hnext.trans_lt u.isLt⟩
    exact ⟨t,hinterval h3 t (show l.val ≤ t.val by dsimp [t]; omega) hnext,rfl⟩
  · have hne : l ≠ u := fun h => hlu.ne (congrArg Fin.val h)
    have hp : ({l,u} : Finset (Fin k)) ⊆ I := insert_subset_iff.mpr ⟨hl, singleton_subset_iff.mpr hu⟩
    have he : ({l,u} : Finset (Fin k)) = I := eq_of_subset_of_card_le hp (by rw [card_pair hne]; omega)
    have hpair : i ∈ ({l,u} : Finset (Fin k)) := he.symm ▸ hi
    rcases mem_insert.mp hpair with heq | heq
    · have hEq : i = l := heq
      exact ⟨u,hu,congrArg (fun x : Fin k => x.val+u.val) hEq,fun H => False.elim (hne (hEq.symm.trans H.symm))⟩
    · have hEq : i = u := mem_singleton.mp heq
      exact ⟨l,hl,(congrArg (fun x : Fin k => x.val+l.val) hEq).trans (Nat.add_comm _ _),
        fun H => False.elim (hne (H.trans hEq))⟩

/-- Colour a shared vertex by the sum of its smallest and largest clique labels modulo k. -/
theorem shared_labels {V : Type} {k : ℕ} (hk : 0 < k) (I : V → Finset (Fin k))
    (hI : ∀ x, (I x).Nonempty)
    (hlin : ∀ {i j : Fin k} {x y : V}, i ≠ j → i ∈ I x → i ∈ I y → j ∈ I x → j ∈ I y → x = y)
    (hinterval : ∀ x, 3 ≤ (I x).card → ∀ j : Fin k,
      (I x).min' (hI x) ≤ j → j ≤ (I x).max' (hI x) → j ∈ I x) :
    ∃ color : V → Fin k, ∀ i, Set.InjOn color {v : V | i ∈ I v ∧ 2 ≤ (I v).card} := by
  let color (v : V) : Fin k := ⟨((I v).min' (hI v) |>.val) + ((I v).max' (hI v) |>.val) |>.mod k,
    Nat.mod_lt _ hk⟩
  refine ⟨color,fun i x hx y hy he => ?_⟩
  obtain ⟨j,hjx,hjEq,hjFixed⟩ := reflected_label (I x) (hI x) hx.2 i hx.1 (hinterval x)
  obtain ⟨t,hty,htEq,htFixed⟩ := reflected_label (I y) (hI y) hy.2 i hy.1 (hinterval y)
  have hsum : i.val+j.val ≡ i.val+t.val [MOD k] := by
    change (i.val+j.val)%k = (i.val+t.val)%k
    rw [hjEq,htEq]
    exact congrArg Fin.val he
  have hsame : j = t := Fin.ext ((Nat.ModEq.add_left_cancel' i.val hsum).eq_of_lt_of_lt j.isLt t.isLt)
  by_cases hij : i = j
  · obtain ⟨p,hpx,hp⟩ := hjFixed hij.symm
    obtain ⟨q,hqy,hq⟩ := htFixed (hsame.symm.trans hij.symm)
    have hpq : p = q := Fin.ext (hp.trans hq.symm)
    have hip : i ≠ p := fun H => by have h := congrArg Fin.val H; omega
    exact hlin hip hx.1 hy.1 hpx (hpq.symm ▸ hqy)
  · exact hlin hij hx.1 hy.1 hjx (hsame.symm ▸ hty)


end CliqueIntervalColoring

namespace CliqueIntervalColoring

open Finset
open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

private theorem unique_or_shared {k : ℕ} {I : Finset (Fin k)} {i j : Fin k}
    (hi : i ∈ I) (hj : j ∈ I) (hsmall : ¬ 2 ≤ I.card) : i = j := by
  exact card_le_one.mp (by omega) i hi j hj

theorem extend_labels {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hcard : ∀ i, (C i).card = k) (hcov : ∀ v, ∃ i, v ∈ C i)
    (P : V → Prop) (hprivate : ∀ {v i j}, ¬ P v → v ∈ C i → v ∈ C j → i=j)
    (color : V → Fin k) (hcol : ∀ i, Set.InjOn color {v : V | v ∈ C i ∧ P v}) :
    (unionGraph C).Colorable k := by
  classical
  have hlocal (i : Fin k) : ∃ f : (C i) → Fin k, Function.Injective f ∧
      ∀ x : (C i), P x → f x = color x := by
    have hcard' : Fintype.card ↥(C i) = (univ : Finset (Fin k)).card := by simp [hcard]
    have hmaps : Set.MapsTo (fun x : (C i) => color x) {x : (C i) | P x}
        ↑(univ : Finset (Fin k)) := fun x _ => mem_univ _
    have hinj : Set.InjOn (fun x : (C i) => color x) {x : (C i) | P x} := by
      intro x hx y hy he
      exact Subtype.ext (hcol i ⟨x.2,hx⟩ ⟨y.2,hy⟩ he)
    obtain ⟨e,he⟩ := hmaps.exists_equiv_extend_of_card_eq hcard' hinj
    exact ⟨fun x => (e x).val,Subtype.val_injective.comp e.injective,he⟩
  let f (i : Fin k) := Classical.choose (hlocal i)
  have hf (i : Fin k) := Classical.choose_spec (hlocal i)
  let idx (v : V) := Classical.choose (hcov v)
  have hm (v : V) : v ∈ C (idx v) := Classical.choose_spec (hcov v)
  let final (v : V) : Fin k := f (idx v) ⟨v,hm v⟩
  have hon (i : Fin k) (v : V) (hv : v ∈ C i) : final v = f i ⟨v,hv⟩ := by
    by_cases h : P v
    · exact ((hf (idx v)).2 ⟨v,hm v⟩ h).trans ((hf i).2 ⟨v,hv⟩ h).symm
    · have he := hprivate h (hm v) hv
      subst i
      rfl
  refine ⟨SimpleGraph.Coloring.mk final ?_⟩
  intro x y hadj
  rw [unionGraph,SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hxy,⟨i,hx,hy⟩ | ⟨i,hy,hx⟩⟩ := hadj
  all_goals
    rw [hon i x hx,hon i y hy]
    intro he
    exact hxy (congrArg Subtype.val ((hf i).1 he))

/-- The order on clique labels only needs to make the large incidence sets convex. -/
theorem colorable_convex_incidence {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (C : Fin k → Finset V) (hcard : ∀ i, (C i).card = k)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) (hcov : ∀ v, ∃ i, v ∈ C i)
    (hinterval : ∀ v : V, 3 ≤ (univ.filter (fun i : Fin k => v ∈ C i)).card →
      ∀ i j t : Fin k, v ∈ C i → v ∈ C j → i ≤ t → t ≤ j → v ∈ C t) :
    (unionGraph C).Colorable k := by
  let I (v : V) : Finset (Fin k) := univ.filter (fun i => v ∈ C i)
  have hmem {v : V} {i : Fin k} : i ∈ I v ↔ v ∈ C i := by simp [I]
  have hne (v : V) : (I v).Nonempty := by obtain ⟨i,hi⟩ := hcov v; exact ⟨i,hmem.mpr hi⟩
  have hlinear {i j : Fin k} {x y : V} (hij : i ≠ j)
      (hix : i ∈ I x) (hiy : i ∈ I y) (hjx : j ∈ I x) (hjy : j ∈ I y) : x = y := by
    apply card_le_one_iff.mp (hint i j hij)
    · exact mem_inter.mpr ⟨hmem.mp hix,hmem.mp hjx⟩
    · exact mem_inter.mpr ⟨hmem.mp hiy,hmem.mp hjy⟩
  have hconv (v : V) (hlarge : 3 ≤ (I v).card) (i : Fin k)
      (hl : (I v).min' (hne v) ≤ i) (hr : i ≤ (I v).max' (hne v)) : i ∈ I v := by
    apply hmem.mpr
    exact hinterval v hlarge _ _ i (hmem.mp (min'_mem _ _)) (hmem.mp (max'_mem _ _)) hl hr
  obtain ⟨colors,hcolors⟩ := shared_labels hk I hne hlinear hconv
  refine extend_labels C hcard hcov (fun v => 2 ≤ (I v).card) ?_ colors ?_
  · intro v i j hnot hi hj
    exact unique_or_shared (hmem.mpr hi) (hmem.mpr hj) hnot
  · intro i x hx y hy he
    exact hcolors i ⟨hmem.mpr hx.1,hx.2⟩ ⟨hmem.mpr hy.1,hy.2⟩ he


end CliqueIntervalColoring

namespace CliqueIntervalColoring

open Finset
open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

private theorem sort_tags {k : ℕ} (hk : 0 < k) (tag : Fin k → ℕ) :
    ∃ rank : Fin k ≃ Fin k, ∀ i j t, tag i = tag j →
      rank i ≤ rank t → rank t ≤ rank j → tag t = tag i := by
  let key (i : Fin k) := i.val + k * tag i
  have keymod (i : Fin k) : key i % k = i.val := by
    simp [key,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  have keydiv (i : Fin k) : key i / k = tag i := by
    rw [show key i = i.val + k * tag i from rfl, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt i.isLt, zero_add]
  have keyinj : Function.Injective key := by
    intro i j h
    apply Fin.ext
    rw [← keymod i, ← keymod j, h]
  let s := univ.image key
  have hcard : s.card = k := by
    simp [s,card_image_of_injective _ keyinj]
  let into : Fin k ≃ s := Equiv.ofBijective
    (fun i => (⟨key i,mem_image_of_mem _ (mem_univ i)⟩ : s))
    ⟨fun i j he => keyinj (congrArg Subtype.val he), fun x => by
      obtain ⟨i,_,he⟩ := mem_image.mp x.2
      exact ⟨i,Subtype.ext he⟩⟩
  let order := s.orderIsoOfFin hcard
  let rank := into.trans order.toEquiv.symm
  have mono {a b} (h : rank a ≤ rank b) : key a ≤ key b := by
    have H := order.monotone h
    change order (order.symm (into a)) ≤ order (order.symm (into b)) at H
    rw [OrderIso.apply_symm_apply,OrderIso.apply_symm_apply] at H
    exact show (into a).val ≤ (into b).val from H
  refine ⟨rank,?_⟩
  intro i j t hij hit htj
  have hl := Nat.div_le_div_right (c := k) (mono hit)
  have hr := Nat.div_le_div_right (c := k) (mono htj)
  rw [keydiv,keydiv] at hl hr
  omega

theorem convex_order_of_disjoint_large {V : Type} [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (C : Fin k → Finset V)
    (hdisj : ∀ {i : Fin k} {v w : V}, v ∈ C i → w ∈ C i →
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card →
      3 ≤ (univ.filter (fun j : Fin k => w ∈ C j)).card → v = w) :
    ∃ σ : Fin k ≃ Fin k, ∀ v : V,
      3 ≤ (univ.filter (fun i : Fin k => v ∈ C (σ i))).card →
      ∀ i j t : Fin k, v ∈ C (σ i) → v ∈ C (σ j) → i ≤ t → t ≤ j →
        v ∈ C (σ t) := by
  classical
  let I (v : V) := univ.filter (fun j : Fin k => v ∈ C j)
  have hmem {v : V} {i : Fin k} : i ∈ I v ↔ v ∈ C i := by simp [I]
  let rep (v : V) (hv : 3 ≤ (I v).card) : Fin k :=
    (I v).min' (card_pos.mp (by omega))
  have hrep (v : V) (hv : 3 ≤ (I v).card) : v ∈ C (rep v hv) :=
    hmem.mp (min'_mem _ _)
  let tag (i : Fin k) : ℕ :=
    if h : ∃ v, v ∈ C i ∧ 3 ≤ (I v).card then
      (rep (Classical.choose h) (Classical.choose_spec h).2).val
    else
      k + i.val
  have tag_iff (i : Fin k) (v : V) (hv : 3 ≤ (I v).card) :
      tag i = (rep v hv).val ↔ v ∈ C i := by
    by_cases h : ∃ w, w ∈ C i ∧ 3 ≤ (I w).card
    · have hwi := (Classical.choose_spec h).1
      have hw := (Classical.choose_spec h).2
      rw [show tag i = (rep (Classical.choose h) hw).val by simp [tag,h]]
      constructor
      · intro he
        have hwr : Classical.choose h ∈ C (rep v hv) := by
          rw [← Fin.ext he]
          exact hrep _ hw
        rwa [← hdisj hwr (hrep v hv) hw hv]
      · intro hvi
        have he : Classical.choose h = v := hdisj hwi hvi hw hv
        subst v
        rfl
    · rw [show tag i = k + i.val by simp [tag,h]]
      exact ⟨fun he => False.elim (by have := (rep v hv).isLt; omega),
        fun hvi => False.elim (h ⟨v,hvi,hv⟩)⟩
  obtain ⟨rank,hrank⟩ := sort_tags hk tag
  refine ⟨rank.symm,?_⟩
  intro v hv i j t hi hj hit htj
  have he : (univ.filter (fun s : Fin k => v ∈ C (rank.symm s))) = (I v).image rank := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hs
      exact ⟨rank.symm s,hmem.mpr hs,rank.apply_symm_apply s⟩
    · rintro ⟨s',hs',rfl⟩
      simpa only [Equiv.symm_apply_apply] using hmem.mp hs'
  rw [he,card_image_of_injective _ rank.injective] at hv
  have htagi := (tag_iff _ _ hv).mpr hi
  have htagj := (tag_iff _ _ hv).mpr hj
  apply (tag_iff _ _ hv).mp
  rw [← htagi]
  apply hrank _ _ _ (htagi.trans htagj.symm)
  · simpa only [Equiv.apply_symm_apply] using hit
  · simpa only [Equiv.apply_symm_apply] using htj

theorem colorable_convex_relabeling {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (C : Fin k → Finset V) (hcard : ∀ i, (C i).card = k)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) (hcov : ∀ v, ∃ i, v ∈ C i)
    (σ : Fin k ≃ Fin k)
    (hinterval : ∀ v : V, 3 ≤ (univ.filter (fun i : Fin k => v ∈ C (σ i))).card →
      ∀ i j t : Fin k, v ∈ C (σ i) → v ∈ C (σ j) → i ≤ t → t ≤ j →
        v ∈ C (σ t)) :
    (unionGraph C).Colorable k := by
  have hrel : (fun x y : V => ∃ j, x ∈ C (σ j) ∧ y ∈ C (σ j)) =
      (fun x y : V => ∃ j, x ∈ C j ∧ y ∈ C j) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨σ j,hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨σ.symm j,by simpa only [Equiv.apply_symm_apply] using hj⟩
  have hg : unionGraph (fun j => C (σ j)) = unionGraph C := by
    simp only [unionGraph,hrel]
  rw [← hg]
  apply colorable_convex_incidence hk (fun j => C (σ j)) (fun i => hcard (σ i))
    (fun i j hij => hint (σ i) (σ j) (σ.injective.ne hij)) _ hinterval
  intro x
  obtain ⟨j,hj⟩ := hcov x
  exact ⟨σ.symm j,by simpa only [Equiv.apply_symm_apply] using hj⟩


end CliqueIntervalColoring

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2

open Finset
open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-- Some clique contains two vertices each incident to at least three cliques, and no
ordering makes all large incidence sets convex. Every clique contains at most two such
vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i : Fin k, 2 ≤ ((C i).filter (fun v =>
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card)).card) →
    (¬ ∃ σ : Fin k ≃ Fin k, ∀ v : V,
      3 ≤ (univ.filter (fun i : Fin k => v ∈ C (σ i))).card →
      ∀ i j t : Fin k, v ∈ C (σ i) → v ∈ C (σ j) → i ≤ t → t ≤ j →
        v ∈ C (σ t)) →
    (∀ i : Fin k, ((C i).filter (fun v =>
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card)).card ≤ 2) →
    (unionGraph C).Colorable k

/-- The non-convex residual case with at least three large-incidence vertices in one clique. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (¬ ∃ σ : Fin k ≃ Fin k, ∀ v : V,
      3 ≤ (univ.filter (fun i : Fin k => v ∈ C (σ i))).card →
      ∀ i j t : Fin k, v ∈ C (σ i) → v ∈ C (σ j) → i ≤ t → t ≤ j →
        v ∈ C (σ t)) →
    (∃ i : Fin k, 3 ≤ ((C i).filter (fun v =>
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card)).card) →
    (unionGraph C).Colorable k

theorem main : H1 → H2 →
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H2 := by
  intro h1 h2 V _ k C hcard hint hcov hex
  classical
  obtain ⟨i,_,_⟩ := hex
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  by_cases hconv : ∃ σ : Fin k ≃ Fin k, ∀ v : V,
      3 ≤ (univ.filter (fun i : Fin k => v ∈ C (σ i))).card →
      ∀ i j t : Fin k, v ∈ C (σ i) → v ∈ C (σ j) → i ≤ t → t ≤ j →
        v ∈ C (σ t)
  · obtain ⟨σ,hσ⟩ := hconv
    exact CliqueIntervalColoring.colorable_convex_relabeling hk C hcard hint hcov σ hσ
  have hsome : ∃ i : Fin k, 2 ≤ ((C i).filter (fun v =>
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card)).card := by
    by_contra! hsmall
    apply hconv
    apply CliqueIntervalColoring.convex_order_of_disjoint_large hk C
    intro j v w hv hw hvlarge hwlarge
    have hj : #((C j).filter (fun x =>
        3 ≤ (univ.filter (fun t : Fin k => x ∈ C t)).card)) ≤ 1 := by
      have hh := hsmall j
      omega
    exact card_le_one.mp hj v (mem_filter.mpr ⟨hv,hvlarge⟩) w (mem_filter.mpr ⟨hw,hwlarge⟩)
  by_cases hthree : ∃ i : Fin k, 3 ≤ ((C i).filter (fun v =>
      3 ≤ (univ.filter (fun j : Fin k => v ∈ C j)).card)).card
  · exact h2 V k C hcard hint hcov hconv hthree
  · refine h1 V k C hcard hint hcov hsome hconv (fun j => ?_)
    by_contra! hj
    exact hthree ⟨j,by omega⟩


end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2
