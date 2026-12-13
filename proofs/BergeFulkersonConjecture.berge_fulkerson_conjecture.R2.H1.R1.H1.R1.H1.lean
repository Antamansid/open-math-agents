import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H1_R1
import Mathlib

/-! Completing four capped matchings by a bipartite residual support.
The weighted Hall argument also handles the edges still needed twice. -/
namespace ResidualTwo
open SimpleGraph Finset Function BergeFulkersonConjecture
open scoped Classical
variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W}


omit [DecidableEq W] in
theorem involutions (a b : W → W) (ha : Involutive a) (hb : Involutive b)
    (fa : ∀ v, a v ≠ v) (fb : ∀ v, b v ≠ v) :
    ∃ c : W → Bool, ∀ v, c (a v) ≠ c v ∧ c (b v) ≠ c v := by
  let f : Equiv.Perm W := (ha.toPerm a).trans (hb.toPerm b)
  have fdef (v : W) : f v = b (a v) := rfl
  have inv (v : W) : f (a (f v)) = a v := by rw [fdef,ha,fdef,hb]
  have sep (k : ℕ) (v : W) : (⇑f)^[k] v ≠ a v := by
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      match k with
      | 0 => exact (fa v).symm
      | 1 => exact fb (a v)
      | k+2 =>
        intro h
        rw [iterate_succ_apply,iterate_succ_apply'] at h
        exact ih k (by omega) (f v) (f.injective (h.trans (inv v).symm))
  let R (v : W) := Set.range (fun i : ℕ => (⇑f)^[i] v)
  have step (v : W) : R (f v) = R v := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+1,iterate_succ_apply _ _ _⟩
    rintro ⟨i,rfl⟩
    obtain ⟨n,pos,h⟩ := (isOfFinOrder_of_finite f).exists_pow_eq_one
    have e : (⇑f)^[n] v=v := by rw [← Equiv.Perm.coe_pow,h]; rfl
    refine ⟨i+(n-1),?_⟩
    dsimp only
    rw [iterate_add_apply,← iterate_succ_apply,show (n-1).succ=n by omega,e]
  let code := Fintype.equivFin (Set W)
  let c (v : W) := decide (code (R v) < code (R (a v)))
  have diff (v : W) : c (a v) ≠ c v := by
    have ne : code (R v) ≠ code (R (a v)) := by
      intro eq
      have m : a v ∈ R v := by rw [code.injective eq]; exact ⟨0,rfl⟩
      obtain ⟨i,hi⟩ := m
      exact sep i v hi
    unfold c
    rw [ha]
    rcases lt_or_gt_of_ne ne with l|l <;> simp [l,not_lt_of_ge l.le]
  refine ⟨c,fun v => ⟨diff v,?_⟩⟩
  have same : c (b v) = c (a v) := by
    have x : R (b v) = R (a v) := by simpa only [fdef,ha v] using step (a v)
    have y : R (a (b v)) = R v := by
      simpa only [fdef,ha (b v),hb v] using (step (a (b v))).symm
    unfold c
    rw [x,y,ha]
  rw [same]
  exact diff v

omit [Fintype W] [DecidableEq W] in
theorem partner (M : G.Subgraph) (h : M.IsPerfectMatching) :
    ∃ a : W → W, Involutive a ∧ (∀ v, a v ≠ v) ∧ (∀ v w, M.Adj v w → a v=w) := by
  have choice := Subgraph.isPerfectMatching_iff.mp h
  let a (v : W) := Classical.choose (choice v)
  have adj (v : W) : M.Adj v (a v) := (Classical.choose_spec (choice v)).1
  have unique (v w : W) (e : M.Adj v w) : a v=w := ((choice v).unique (adj v) e)
  exact ⟨a, fun v => unique _ _ ((M.symm.iff _ _).mp (adj v)),fun v => (adj v).ne.symm,unique⟩

omit [DecidableEq W] in
theorem color_pair (A B : G.Subgraph) (ha : A.IsPerfectMatching) (hb : B.IsPerfectMatching) :
    ∃ c : W → Bool, ∀ v w, A.Adj v w ∨ B.Adj v w → c v ≠ c w := by
  obtain ⟨a,ia,fa,ma⟩ := partner A ha
  obtain ⟨b,ib,fb,mb⟩ := partner B hb
  obtain ⟨c,h⟩ := involutions a b ia ib fa fb
  refine ⟨c,?_⟩
  rintro v w (e|e)
  · rw [← ma v w e]
    exact (h v).1.symm
  · rw [← mb v w e]
    exact (h v).2.symm

theorem permutation (w : W → W → ℕ) (k : ℕ) (pos : 0 < k)
    (sym : ∀ a b, w a b=w b a) (deg : ∀ a, ∑ b, w a b=k) :
    ∃ f : W → W, Bijective f ∧ ∀ v, 0 < w v (f v) := by
  let t (a : W) := univ.filter (fun b => 0 < w a b)
  have hall (s : Finset W) : s.card ≤ (s.biUnion t).card := by
    let B := s.biUnion t
    have row (a : W) (ha : a ∈ s) : ∑ b ∈ B, w a b=k := by
      refine Eq.trans (sum_subset (subset_univ B) ?_) (deg a)
      intro b _ no
      exact Nat.eq_zero_of_not_pos fun p =>
        no (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,p⟩⟩)
    have col (b : W) : ∑ a ∈ s, w a b ≤ k := by
      calc
        _ = ∑ a ∈ s, w b a := sum_congr rfl fun a _ => sym _ _
        _ ≤ ∑ a, w b a := sum_le_sum_of_subset (subset_univ s)
        _ = k := deg b
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _a ∈ s, k := by simp
      _ = ∑ a ∈ s, ∑ b ∈ B, w a b := (sum_congr rfl row).symm
      _ = ∑ b ∈ B, ∑ a ∈ s, w a b := sum_comm
      _ ≤ ∑ _b ∈ B, k := sum_le_sum fun b _ => col b
      _ = _ := by simp [B]
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨f,⟨inj,Injective.surjective_of_finite (Equiv.refl W) inj⟩,
    fun v => (mem_filter.mp (hit v)).2⟩

theorem take_matching (w : W → W → ℕ) (k : ℕ) (pos : 0 < k)
    (sym : ∀ a b, w a b=w b a) (deg : ∀ a, ∑ b, w a b=k)
    (ok : ∀ a b, 0 < w a b → G.Adj a b)
    (c : W → Bool) (diff : ∀ a b, 0 < w a b → c a ≠ c b) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ a b, M.Adj a b → 0 < w a b := by
  obtain ⟨f,bij,hit⟩ := permutation w k pos sym deg
  let A (a b : W) := (c a = true ∧ f a=b) ∨ (c b = true ∧ f b=a)
  have paid (a b : W) (h : A a b) : 0 < w a b := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hit _
    · rw [sym]; exact hit _
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := A
      adj_sub := fun h => ok _ _ (paid _ _ h)
      edge_vert := by simp
      symm := ⟨fun _ _ h => Or.symm h⟩ }
  refine ⟨M,Subgraph.isPerfectMatching_iff.mpr ?_,paid⟩
  intro a
  change ∃! b, A a b
  by_cases h : c a = true
  · refine ⟨f a,Or.inl ⟨h,rfl⟩,?_⟩
    rintro b (⟨_,eq⟩|⟨hb,eq⟩)
    · exact eq.symm
    · have ne := diff b (f b) (hit b)
      rw [eq,h,hb] at ne
      contradiction
  obtain ⟨b,eq⟩ := bij.2 a
  have ne := diff b (f b) (hit b)
  rw [eq] at ne
  have cb : c b=true := by cases x : c b <;> cases y : c a <;> simp_all
  refine ⟨b,Or.inr ⟨cb,eq⟩,?_⟩
  rintro z (⟨q,_⟩|⟨_,q⟩)
  · contradiction
  exact bij.1 (q.trans eq.symm)

noncomputable def mult (M : Fin 4 → G.Subgraph) (a b : W) : ℕ :=
  (univ.filter fun i => (M i).Adj a b).card

omit [DecidableEq W] in
theorem indicator (M : G.Subgraph) (perf : M.IsPerfectMatching) (a : W) :
    (∑ b, if M.Adj a b then 1 else 0 : ℕ) = 1 := by
  obtain ⟨b,hb,uniq⟩ := Subgraph.isPerfectMatching_iff.mp perf a
  rw [sum_eq_single b]
  · simp [hb]
  · intro j _ ne
    exact if_neg (fun h => ne (uniq j h))
  · simp

theorem criterion [DecidableRel G.Adj] (cub : IsCubic G) (M : Fin 4 → G.Subgraph)
    (perf : ∀ i, (M i).IsPerfectMatching) (cap : ∀ a b, G.Adj a b → mult M a b ≤ 2) :
    (∃ A B : G.Subgraph, A.IsPerfectMatching ∧ B.IsPerfectMatching ∧
      ∀ a b, G.Adj a b → (if A.Adj a b then 1 else 0) +
        (if B.Adj a b then 1 else 0) + mult M a b = 2) ↔
    (∃ c : W → Bool, ∀ a b, G.Adj a b → mult M a b < 2 → c a ≠ c b) := by
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    obtain ⟨c,ok⟩ := color_pair A B hA hB
    refine ⟨c,?_⟩
    intro a b edge lt
    apply ok
    by_contra! none
    have e := h _ _ edge
    rw [if_neg none.1,if_neg none.2] at e
    omega
  rintro ⟨c,diff⟩
  let w (a b : W) := if G.Adj a b then 2 - mult M a b else 0
  have sym (a b : W) : w a b=w b a := by
    have eq : mult M a b = mult M b a := by
      unfold mult
      congr 1
      ext i
      simp only [mem_filter,(M i).symm.iff a b]
    simp only [w,G.adj_comm (u := a) (v := b),eq]
  have ok (a b : W) (p : 0 < w a b) : G.Adj a b ∧ mult M a b < 2 := by
    unfold w at p
    split at p
    · exact ⟨by assumption,by omega⟩
    · omega
  have row (a : W) : ∑ b, w a b=2 := by
    have all : ∑ b, mult M a b = 4 := by
      unfold mult
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ _i : Fin 4, (1:ℕ) := sum_congr rfl fun i _ => indicator _ (perf i) a
        _ = _ := by simp
    have eq (b : W) : w a b + mult M a b = if G.Adj a b then 2 else 0 := by
      by_cases e : G.Adj a b
      · simp only [w,if_pos e,Nat.sub_add_cancel (cap _ _ e)]
      have empty : (univ.filter fun i => (M i).Adj a b) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => e ((M i).adj_sub (mem_filter.mp hi).2)
      simp [w,e,mult,empty]
    have s := sum_congr (s₁ := univ) rfl (fun b _ => eq b)
    have mem : (univ.filter (G.Adj a)) = G.neighborFinset a := by ext b; simp
    rw [sum_add_distrib,all,← sum_filter (G.Adj a) (fun _ => (2:ℕ)),mem,sum_const,smul_eq_mul,
      G.card_neighborFinset_eq_degree,cub a] at s
    omega
  obtain ⟨A,hA,use⟩ := take_matching w 2 (by decide) sym row
    (fun a b p => (ok a b p).1) c (fun a b p => diff a b (ok a b p).1 (ok a b p).2)
  let r (a b : W) := w a b - if A.Adj a b then 1 else 0
  have rg (a b : W) : (if A.Adj a b then 1 else 0) ≤ w a b := by
    split
    · exact use _ _ (by assumption)
    · exact Nat.zero_le _
  have rs (a b : W) : r a b=r b a := by
    simp only [r,sym a b,A.symm.iff a b]
  have one (a : W) : ∑ b, r a b=1 := by
    unfold r
    rw [sum_tsub_distrib _ (fun b _ => rg a b),row,indicator A hA]
  have edge (a b : W) (h : 0 < r a b) : G.Adj a b :=
    (ok a b (h.trans_le (Nat.sub_le _ _))).1
  let B : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => 0 < r a b
      adj_sub := fun h => edge _ _ h
      edge_vert := by simp
      symm := ⟨fun a b h => (rs a b) ▸ h⟩ }
  have repr (a b : W) : (if B.Adj a b then 1 else 0) = r a b := by
    have le := (single_le_sum (f := r a) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans (one a).le
    split
    · rename_i h
      change 0 < r a b at h
      omega
    · rename_i h
      change ¬0 < r a b at h
      omega
  have hB : B.IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro a
    have h := one a
    simp_rw [← repr] at h
    rw [← card_filter] at h
    obtain ⟨b,hb⟩ := card_eq_one.mp h
    have test (u : W) : B.Adj a u ↔ u=b := by
      simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
        (show u ∈ univ.filter (B.Adj a) ↔ u ∈ ({b} : Finset W) by rw [hb])
    exact ⟨b,(test _).mpr rfl,fun u hu => (test u).mp hu⟩
  refine ⟨A,B,hA,hB,?_⟩
  intro a b adj
  by_cases v : B.Adj a b
  · rw [if_pos v]
    have rr := repr a b
    rw [if_pos v] at rr
    have g := rg a b
    have l := cap a b adj
    unfold r w at rr
    unfold w at g
    rw [if_pos adj] at g rr
    omega
  · rw [if_neg v]
    have rr := repr a b
    rw [if_neg v] at rr
    have g := rg a b
    have l := cap a b adj
    unfold r w at rr
    unfold w at g
    rw [if_pos adj] at g rr
    omega

end ResidualTwo

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro W _ _ K _ cub M perf cap
  exact ResidualTwo.criterion cub M perf cap

