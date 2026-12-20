import OMAReductions.R_mo_464253_R1
import Mathlib

/-! Finite overgroups by small conjugation orbits and trace simplices.

A minimal subgroup normalized by M is simple. Indeed, distinct
conjugates of one of its minimal normal subgroups commute. If they
are abelian we contradict the centralizer input. Otherwise choose a
noncentral element from each. The corresponding matrices are linearly
independent, as seen by commuting any relation with the individual
factors. The resulting orbit is too small to be nontrivial.

The innerness hypothesis now forces any nontrivial normal subgroup of
the cover to contain M. The core condition makes the cover simple.
The last input is purely abstract. In the alternating and classical
cases look for affine translations with all nonzero translations
conjugate. Their matrices would form too large a Euclidean simplex.
The argument needs no numerical assumption on the cover index.

Paper justification of the four remaining inputs, using CFSG.

The Monster is determined by simplicity and its order (Artin and
Teague). Its Schur multiplier is trivial, hence projective representations
over algebraically closed fields lift. The minimum linear degree is
196883 over the complex numbers and at least 196882 in all characteristics.
Its minimum permutation degree is 97239461142009186000, giving H2.

For H1, the natural complex module V is irreducible for M by minimality.
The N-isotypic summands are permuted trivially by M by the permutation
bound. Thus the restriction is isotypic, of degree a with multiplicity b.
Scalar N is excluded by odd special orthogonal degree. If b exceeds one,
the commutant of N and its double commutant are both normalized by M
and have dimensions b² and a². The smaller is below 196883 since ab
equals this nonsquare. It is fixed pointwise by M by minimality,
contradicting Schur's lemma. Hence b is one, giving H1.
For H3 the outer automorphism group is solvable by Schreier (also for
cyclic simple groups), so the conjugation action of M is inner.

For H4 there is no larger sporadic. An alternating overgroup has at
least the minimum permutation degree in letters, so contains a copy
of the symmetric group on 2^36 letters by a sign correction on two
spare letters. Use the regular translations of the binary vector space.
A simple group of Lie type containing M has projective degree at least
196882 in defining characteristic. This excludes exceptional types.
In the remaining classical groups the natural dimension is at least
196882, so embed SL(37,q) in a coordinate block or on 37 hyperbolic
pairs by a matrix and its inverse transpose. For unitary groups take
entries in the fixed field. The perfect subgroup lies in the derived
group, and spare coordinates ensure it survives the projective quotient.
Use the translations in the last column above the diagonal, with their
nonzero vectors conjugate by SL(36,q). In both constructions at least
2^36 translations are available, more than 196883²+2.

References include the ATLAS entry M, Burness on soluble subgroups
of sporadic groups, section 3, and Bradford and Thom, Short laws
for finite groups of Lie type, Appendix A.
https://brauer.maths.qmul.ac.uk/Atlas/spor/M/
https://seis.bristol.ac.uk/~tb13602/docs/sporadic_sol_final.pdf
https://ems.press/content/serial-article-files/48943
https://doi.org/10.1080/00927879408825189
-/

namespace OMA.R_mo_464253_R1_H2_R1
open OMA.S_mo_464253 Subgroup

/-- The irreducibility input for finite subgroups normalized by the Monster. -/
def H1 : Prop := ∀ M N : Subgroup SO, IsSimpleGroup M → Nat.card M = monsterOrder →
    Finite N → N ≠ ⊥ → M ≤ normalizer (N : Set SO) → centralizer (N : Set SO) = ⊥

/-- Only the small-action consequence of the minimum permutation degree is needed. -/
def H2 : Prop := ∀ M K : Subgroup SO, IsSimpleGroup M → Nat.card M = monsterOrder →
    Nat.card (Set.range (fun g : M => K.map (MulAut.conj g.val).toMonoidHom)) ≤
      196883 * 196883 → M ≤ normalizer (K : Set SO)

/-- Innerness of simple-group actions, a consequence of Schreier's theorem. -/
def H3 : Prop := ∀ M N : Subgroup SO, IsSimpleGroup M → Nat.card M = monsterOrder →
    Finite N → IsSimpleGroup N → M ≤ normalizer (N : Set SO) →
      M ≤ N ⊔ centralizer (N : Set SO)

/-- Abstract finite group input, with no orthogonal representation assumed.
In the alternating and large classical families use translations in an
affine special linear group. All nonidentity translations are conjugate. -/
def H4 : Prop := ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ∀ B : Subgroup G, IsSimpleGroup B → Nat.card B = monsterOrder → B ≠ ⊤ →
      ∃ (z : G) (f : Fin (196883 * 196883 + 2) → G), z ≠ 1 ∧
        ∀ i j, i ≠ j → IsConj ((f i)⁻¹ * f j) z

section General
variable {G : Type} [Group G]

lemma fin_sub {K N : Subgroup G} (h : K ≤ N) [Finite N] : Finite K :=
  Finite.of_injective _ (Subgroup.inclusion_injective h)

lemma smallest {L N : Subgroup G} [Finite N] (hn : N ≠ ⊥)
    (hl : L ≤ normalizer (N : Set G)) :
    ∃ K : Subgroup G, K ≤ N ∧ K ≠ ⊥ ∧ L ≤ normalizer (K : Set G) ∧
      ∀ J : Subgroup G, J ≤ N → J ≠ ⊥ → L ≤ normalizer (J : Set G) →
        Nat.card K ≤ Nat.card J := by
  classical
  let P (n : ℕ) := ∃ K : Subgroup G, K ≤ N ∧ K ≠ ⊥ ∧
    L ≤ normalizer (K : Set G) ∧ Nat.card K = n
  have he : ∃ n, P n := ⟨_,N,le_rfl,hn,hl,rfl⟩
  obtain ⟨K,hs,hk,hlk,hc⟩ := Nat.find_spec he
  refine ⟨K,hs,hk,hlk,?_⟩
  intro J hj hj' hlj
  rw [hc]
  exact Nat.find_min' he ⟨J,hj,hj',hlj,rfl⟩

lemma normal_inf {L A B : Subgroup G} (ha : L ≤ normalizer (A : Set G))
    (hb : L ≤ normalizer (B : Set G)) : L ≤ normalizer ((A ⊓ B : Subgroup G) : Set G) := by
  apply le_normalizer_iff.mpr
  intro x hx a h
  exact ⟨le_normalizer_iff.mp ha _ hx _ h.1,le_normalizer_iff.mp hb _ hx _ h.2⟩

lemma central_of_disjoint {A B N : Subgroup G} (ha : A ≤ N) (hb : B ≤ N)
    (hna : N ≤ normalizer (A : Set G)) (hnb : N ≤ normalizer (B : Set G))
    (he : A ⊓ B = ⊥) : A ≤ centralizer (B : Set G) := by
  intro a ha'
  apply mem_centralizer_iff.mpr
  intro b hb'
  have ht : b*a*b⁻¹*a⁻¹ ∈ A ⊓ B := by
    refine ⟨A.mul_mem (le_normalizer_iff.mp hna b (hb hb') a ha') (A.inv_mem ha'),?_⟩
    rw [mul_assoc,mul_assoc]
    exact B.mul_mem hb' (by rw [← mul_assoc]; exact le_normalizer_iff.mp hnb a (ha ha') _ (B.inv_mem hb'))
  rw [he,mem_bot] at ht
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp ht)

lemma orbit_le {M N K : Subgroup G} (hn : M ≤ normalizer (N : Set G))
    (hk : K ≤ N) (hkn : N ≤ normalizer (K : Set G)) (g : M) :
    K.map (MulAut.conj g.val).toMonoidHom ≤ N ∧
      N ≤ normalizer (K.map (MulAut.conj g.val).toMonoidHom : Set G) := by
  have he : N.map (MulAut.conj g.val).toMonoidHom = N :=
    mem_normalizer_iff_map_conj_eq.mp (hn g.property)
  exact ⟨(map_mono hk).trans_eq he,he.ge.trans ((map_mono hkn).trans (le_normalizer_map _))⟩

lemma orbit_invariant (M K : Subgroup G) :
    M ≤ normalizer ((⨆ g : M, K.map (MulAut.conj g.val).toMonoidHom : Subgroup G) : Set G) := by
  apply le_normalizer_iff.mpr
  intro x hx k hk
  let f := (MulAut.conj x).toMonoidHom
  have hm : (⨆ g : M, K.map (MulAut.conj g.val).toMonoidHom).map f ≤
      ⨆ g : M, K.map (MulAut.conj g.val).toMonoidHom := by
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro g
    apply le_iSup_of_le (⟨x,hx⟩ * g : M)
    rw [Subgroup.map_map]
    change K.map _ ≤ K.map (MulAut.conj (x*g.val)).toMonoidHom
    rw [map_mul]
    exact le_rfl
  exact hm (mem_map.mpr ⟨k,hk,rfl⟩)
end General

lemma count_noncommuting {ι : Type} [Finite ι] {d : ℕ}
    (A : ι → Subgroup ↥(Matrix.specialUnitaryGroup (Fin d) ℝ))
    (hbad : ∀ i, ¬ A i ≤ centralizer (A i : Set _))
    (hcross : ∀ i j, i ≠ j → A i ≤ centralizer (A j : Set _)) :
    Nat.card ι ≤ d*d := by
  classical
  let _ := Fintype.ofFinite ι
  have hex (i : ι) : ∃ x ∈ A i, ∃ y ∈ A i, y*x ≠ x*y := by
    by_contra! h
    exact hbad i fun x hx => mem_centralizer_iff.mpr (h x hx)
  choose x hx y hy hfail using hex
  have hl : LinearIndependent ℝ (fun i => (x i).val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have he : ∑ j, g j • ((y i).val * (x j).val - (x j).val * (y i).val) = 0 := by
      have hh := congrArg (fun z => (y i).val * z - z * (y i).val) hg
      simpa only [smul_sub,Finset.sum_sub_distrib,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_sum,Matrix.sum_mul,mul_zero,zero_mul,sub_self] using hh
    rw [Finset.sum_eq_single i] at he
    · exact (smul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (fun h => hfail i (Subtype.ext h)))
    · intro j _ hji
      have hh := mem_centralizer_iff.mp (hcross j i hji (hx j)) _ (hy i)
      have hd : (y i).val * (x j).val = (x j).val * (y i).val :=
        congrArg (fun z : Matrix.specialUnitaryGroup (Fin d) ℝ => z.val) hh
      rw [hd,sub_self,smul_zero]
    · simp
  rw [Nat.card_eq_fintype_card]
  simpa only [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] using
    hl.fintype_card_le_finrank

section General
variable {G : Type} [Group G]

lemma orbit_properties {M N K : Subgroup G} [Finite N]
    (hn : M ≤ normalizer (N : Set G)) (hk : K ≤ N)
    (hkn : N ≤ normalizer (K : Set G)) (hkne : K ≠ ⊥)
    (hmin : ∀ J : Subgroup G, J ≤ N → J ≠ ⊥ → N ≤ normalizer (J : Set G) →
        Nat.card K ≤ Nat.card J) (g : M) :
    let A := K.map (MulAut.conj g.val).toMonoidHom
    A ≤ N ∧ N ≤ normalizer (A : Set G) ∧ A ≠ ⊥ ∧ Nat.card A = Nat.card K ∧
      ∀ B : Subgroup G, B ≤ N → N ≤ normalizer (B : Set G) → Nat.card B = Nat.card K →
        A ≠ B → A ≤ centralizer (B : Set G) := by
  intro A
  obtain ⟨ha,hna⟩ := orbit_le hn hk hkn g
  have he : Nat.card A = Nat.card K := card_map_of_injective (MulAut.conj g.val).injective
  refine ⟨ha,hna,fun hh => hkne ((map_eq_bot_iff_of_injective K
      (MulAut.conj g.val).injective).mp hh),he,?_⟩
  intro B hb hnb hc hne
  have hfa : Finite A := fin_sub ha
  have hfb : Finite B := fin_sub hb
  apply central_of_disjoint ha hb hna hnb
  by_contra ht
  have hh := hmin (A ⊓ B) (inf_le_left.trans ha) ht (normal_inf hna hnb)
  exact hne ((eq_of_le_of_card_ge inf_le_left (he.le.trans hh)).symm.trans
    (eq_of_le_of_card_ge inf_le_right (hc.le.trans hh)))

end General

lemma normalized_simple (h1 : H1) (h2 : H2) {M N : Subgroup SO}
    (hm : IsSimpleGroup M) (ho : Nat.card M = monsterOrder)
    (hf : Finite N) (hn : N ≠ ⊥) (hnm : M ≤ normalizer (N : Set SO))
    (hmin : ∀ J : Subgroup SO, J ≤ N → J ≠ ⊥ → M ≤ normalizer (J : Set SO) →
      Nat.card N ≤ Nat.card J) : IsSimpleGroup N := by
  classical
  have hmfin : Finite M := (Nat.card_pos_iff.mp
    (show 0 < Nat.card M by rw [ho]; unfold monsterOrder; positivity)).2
  obtain ⟨K,hk,hkne,hkn,hkm⟩ := smallest hn (le_normalizer (H:=N))
  let A (g : M) := K.map (MulAut.conj g.val).toMonoidHom
  have hp := orbit_properties hnm hk hkn hkne hkm
  let Y := ⨆ g : M, A g
  have hy : Y ≤ N := iSup_le fun g => (hp g).1
  have hyn : Y ≠ ⊥ := fun h => (hp 1).2.2.1 (eq_bot_iff.mpr ((le_iSup A 1).trans h.le))
  have hcy := h1 M Y hm ho (fin_sub hy) hyn (orbit_invariant M K)
  have hc (g i : M) (hne : A g ≠ A i) : A g ≤ centralizer (A i : Set SO) :=
    (hp g).2.2.2.2 (A i) (hp i).1 (hp i).2.1 (hp i).2.2.2.1 hne
  have hnon (g : M) : ¬ A g ≤ centralizer (A g : Set SO) := by
    intro ht
    have hh : Y ≤ centralizer (A g : Set SO) := by
      apply iSup_le
      intro i
      by_cases he : A i = A g
      · rw [he]; exact ht
      · exact hc i g he
    exact (hp g).2.2.1 (eq_bot_iff.mpr ((le_centralizer_iff.mp hh).trans hcy.le))
  have hfin : Finite (Set.range A) := Set.finite_coe_iff.mpr (Set.finite_range A)
  have hsize : Nat.card (Set.range A) ≤ 196883 * 196883 := by
    apply count_noncommuting (fun i : Set.range A => i.val)
    · rintro ⟨_,g,rfl⟩
      exact hnon g
    · rintro ⟨_,g,rfl⟩ ⟨_,i,rfl⟩ hne
      exact hc g i (fun h => hne (Subtype.ext h))
  have hmk := h2 M K hm ho hsize
  have he := eq_of_le_of_card_ge hk (hmin K hk hkne hmk)
  refine Subgroup.isSimpleGroup_iff.mpr ⟨hn,?_⟩
  intro J hj hnormal
  by_cases h : J = ⊥
  · exact Or.inl h
  · have hh := hkm J hj h ((normal_subgroupOf_iff_le_normalizer hj).mp hnormal)
    rw [he] at hh
    exact Or.inr (eq_of_le_of_card_ge hj hh)

open Matrix
open scoped Matrix
variable {n : ℕ}

lemma trace_gap {z : ↥(Matrix.specialUnitaryGroup (Fin n) ℝ)} (hz : z ≠ 1) :
    (1 : Matrix (Fin n) (Fin n) ℝ).trace ≠ z.val.trace := by
  intro he
  have hid : z.valᴴ * z.val = 1 :=
    congrArg (fun x : Matrix.specialUnitaryGroup (Fin n) ℝ => x.val) (inv_mul_cancel z)
  have heq : z.val - 1 = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_sub,conjTranspose_one,sub_mul,mul_sub,hid,mul_one,one_mul,
      trace_sub,trace_sub,trace_sub,trace_conjTranspose,star_trivial,he]
    ring
  exact hz (Subtype.ext (sub_eq_zero.mp heq))

lemma trace_conjugate {x y : ↥(Matrix.specialUnitaryGroup (Fin n) ℝ)} (h : IsConj x y) : x.val.trace = y.val.trace := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp h
  change x.val.trace = (c.val * x.val * (c⁻¹).val).trace
  have hi : (c⁻¹).val * c.val = 1 := congrArg (fun x : Matrix.specialUnitaryGroup (Fin n) ℝ => x.val) (inv_mul_cancel c)
  rw [Matrix.trace_mul_cycle,hi,one_mul]

lemma simplex_bound {ι : Type} [Fintype ι] (f : ι → ↥(Matrix.specialUnitaryGroup (Fin n) ℝ)) {z : ↥(Matrix.specialUnitaryGroup (Fin n) ℝ)} (hz : z ≠ 1)
    (h : ∀ i j, i ≠ j → IsConj ((f i)⁻¹ * f j) z) :
    Fintype.card ι ≤ n*n + 1 := by
  classical
  let v (i : ι) := ((f i).val,(1:ℝ))
  have hl : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hu := congrArg Prod.fst hg
    have hs := congrArg Prod.snd hg
    simp [v,Prod.fst_sum] at hu
    simp [v,Prod.snd_sum] at hs
    have he : ∑ j, g j * (((f i)⁻¹).val * (f j).val).trace = 0 := by
      have hh := congrArg (fun A => (((f i)⁻¹).val * A).trace) hu
      simpa only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
        smul_eq_mul,mul_zero,Matrix.trace_zero] using hh
    have ht : ∑ j, g j * ((((f i)⁻¹).val * (f j).val).trace - z.val.trace) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,he,← Finset.sum_mul,hs,zero_mul,sub_zero]
    rw [Finset.sum_eq_single i] at ht
    · have h1 : ((f i)⁻¹).val * (f i).val = 1 := congrArg (fun x : Matrix.specialUnitaryGroup (Fin n) ℝ => x.val) (inv_mul_cancel (f i))
      rw [h1] at ht
      exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr (trace_gap hz))
    · intro j _ hji
      have hj : (((f i)⁻¹).val * (f j).val).trace = z.val.trace :=
        trace_conjugate (h i j hji.symm)
      rw [hj,sub_self,mul_zero]
    · simp
  simpa only [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,
    Fintype.card_fin,mul_one] using hl.fintype_card_le_finrank

lemma cover_simple (h1 : H1) (h2 : H2) (h3 : H3) {M P : Subgroup SO}
    (hm : IsSimpleGroup M) (ho : Nat.card M = monsterOrder) (hf : Finite P)
    (hc : M ⋖ P) (hcore : (M.subgroupOf P).normalCore = ⊥) : IsSimpleGroup P := by
  refine Subgroup.isSimpleGroup_iff.mpr ⟨ne_bot_of_gt (bot_le.trans_lt hc.lt),?_⟩
  intro L hl hnormal
  by_cases h : L = ⊥
  · exact Or.inl h
  have hlf := fin_sub hl
  have hml := hc.le.trans ((normal_subgroupOf_iff_le_normalizer hl).mp hnormal)
  obtain ⟨N,hnl,hn,hnm,hmin⟩ := smallest h hml
  have hnf := fin_sub hnl
  have hns := normalized_simple h1 h2 hm ho hnf hn hnm
    (fun J hj => hmin J (hj.trans hnl))
  have hmn := h3 M N hm ho hnf hns hnm
  rw [h1 M N hm ho hnf hn hnm,sup_bot_eq] at hmn
  rcases hc.eq_or_eq (hmn.trans hnl) hl with rfl | he
  · rw [Subgroup.normalCore_eq_self] at hcore
    have hh := congrArg (Subgroup.map P.subtype) hcore
    rw [subgroupOf_map_subtype,inf_eq_left.mpr hl,Subgroup.map_bot] at hh
    exact False.elim (h hh)
  · exact Or.inr he

lemma transport {G : Type} [Group G] {M P : Subgroup G} (h : M ≤ P)
    (hm : IsSimpleGroup M) : IsSimpleGroup (M.subgroupOf P) :=
  (subgroupOfEquivOfLe h).isSimpleGroup

lemma lift_conj {G : Type} [Group G] {P : Subgroup G} {a b z : P}
    (h : IsConj (a⁻¹*b) z) : IsConj (a.val⁻¹ * b.val) z.val := by
  obtain ⟨u,hu⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨u.val,congrArg P.subtype hu⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_464253_R1.H2 := by
  intro h1 h2 h3 h4 M P hm ho hf hc hcore _
  have hs := cover_simple h1 h2 h3 hm ho hf hc hcore
  let e := subgroupOfEquivOfLe hc.le
  obtain ⟨z,f,hz,he⟩ := h4 P (M.subgroupOf P) (transport hc.le hm)
    ((Nat.card_congr e.toEquiv).trans ho)
    (fun ht => hc.lt.not_ge (subgroupOf_eq_top.mp ht))
  have hz' : z.val ≠ 1 := fun h => hz (Subtype.ext h)
  have he' : ∀ i j, i ≠ j → IsConj ((f i).val⁻¹ * (f j).val) z.val := by
    intro i j hij
    exact lift_conj (he i j hij)
  have hb := simplex_bound (fun i => (f i).val) hz' he'
  rw [Fintype.card_fin] at hb
  omega

end OMA.R_mo_464253_R1_H2_R1
