import OMAReductions.R_mo_275054_R1
import Mathlib

/-!
It suffices for the numbers of prime divisors of solvable and simple groups
to grow more slowly than every positive power of the element order cap.
The rates may be unrelated and need not be polylogarithmic.

The counting step H1 is purely finite. It compares a product of distinct
integers with a small factorial and the product of the supporting primes.
The reduction uses the group-theoretic lifting argument of @yxchen-leo.
-/

namespace OMA.R_mo_275054_R1_H3_R2
open OMA.S_mo_275054 Finset

/-- Finite density bound with arbitrary sparse prime support. -/
def H1 : Prop := ∀ n r : ℕ, 1 < n → 0 < r → ∀ B P : Finset ℕ,
  B ⊆ Icc 1 n → (∀ p ∈ P, 0 < p ∧ p ≤ n) →
  (∀ m ∈ B, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P) →
  (r * (P.card + 1)) ^ (4*r) ≤ n → r * B.card ≤ 5*n

/-- Subpower prime support of solvable groups. -/
def H2 : Prop := ∀ r : ℕ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℕ,
  (r * (b+1)) ^ (8*r) ≤ n ∧
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → (∀ g : G, orderOf g ≤ n) →
    (Nat.card G).primeFactors.card ≤ b

/-- Subpower prime support of simple groups. -/
def H3 : Prop := ∀ r : ℕ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℕ,
  (r * (b+1)) ^ (8*r) ≤ n ∧
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∀ g : G, orderOf g ≤ n) →
    (Nat.card G).primeFactors.card ≤ b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-275054.R1.H3.R1.lean
-- Credit to @yxchen-leo for Lift through charge below.
section Lift

open Subgroup Group

variable {G H : Type} [Group G] [Group H]

/-- A minimal supplement of the kernel has its own kernel in the Frattini subgroup. -/
private theorem kernel_frattini (j : G →* H)
    (hm : ∀ U : Subgroup G, ∀ (_ : ∀ x : G, ∃ y ∈ U, j y = j x), U = ⊤) :
    j.ker ≤ frattini G := by
  rw [frattini, Order.radical]
  apply le_iInf
  intro U
  apply le_iInf
  intro hu
  change IsCoatom U at hu
  by_contra h
  have ht : U ⊔ j.ker = ⊤ := hu.2 _ (lt_of_le_not_ge le_sup_left
    (fun h' => h (le_trans le_sup_right h')))
  apply hu.1 (hm U _)
  intro x
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_of_normal_right.mp (ht.ge (mem_top x))
  refine ⟨y, hy, ?_⟩
  rw [map_mul, MonoidHom.mem_ker.mp hz, mul_one]

/-- Lift a solvable subgroup through a homomorphism onto its image.
The lift can be made inside any specified subgroup with sufficient image. -/
private theorem lift_solvable [Finite G] (f : G →* H) (L : Subgroup G)
    (Y : Subgroup H) (hY : Group.IsSolvable Y) (hL : Y ≤ L.map f) :
    ∃ M : Subgroup G, M ≤ L ∧ M.map f = Y ∧ Group.IsSolvable M := by
  classical
  let S : Set (Subgroup G) := {M | M ≤ L ∧ M.map f = Y}
  have hs : S.Nonempty := by
    refine ⟨L ⊓ Y.comap f, inf_le_left, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hL hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite S).exists_minimal hs
  have m : M.map f = Y := hM.2
  let j : M →* Y := (f.comp M.subtype).codRestrict Y
    (fun x => m ▸ (show f x ∈ M.map f from ⟨x, x.property, rfl⟩))
  have hk : j.ker ≤ frattini M := by
    apply kernel_frattini
    intro U hu
    have hu' : (U.map M.subtype).map f = Y := by
      apply le_antisymm
      · exact (Subgroup.map_mono (f := f) (map_subtype_le U)).trans_eq m
      · rw [← m]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, he⟩ := hu ⟨x, hx⟩
        exact ⟨y, ⟨y, hy, rfl⟩, congrArg (fun z : Y => z.val) he⟩
    have hle : M ≤ U.map M.subtype :=
      hmin (show U.map M.subtype ∈ S from ⟨(map_subtype_le U).trans hM.1, hu'⟩)
        (map_subtype_le U)
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.property
    exact M.subtype_injective he ▸ hy
  have hnil : IsNilpotent (frattini M) := frattini_nilpotent
  exact ⟨M, hM.1, m, isSolvable_of_ker_le_range (frattini M).subtype j
    (by rw [range_subtype]; exact hk)⟩

end Lift

section SylowLift

open Subgroup

variable {G : Type} [Group G]

private theorem solvable_sup (M P : Subgroup G) (hn : M ≤ normalizer P)
    (hM : Group.IsSolvable M) (hP : Group.IsSolvable P) :
    Group.IsSolvable (M ⊔ P : Subgroup G) := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hn
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  apply (Group.isSolvable_iff_subgroup_quotient (P.subgroupOf (M ⊔ P))).mpr
  constructor
  · exact Group.isSolvable_of_isSolvable_injective
      (f := (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).toMonoidHom)
      (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).injective
  · let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient M P hn
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- If p divides the order of the kernel, one can add p to the prime
support of every solvable subgroup of the quotient and stay solvable. -/
theorem add_prime [Finite G] (N : Subgroup G) [N.Normal]
    (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card N)
    (Y : Subgroup (G ⧸ N)) (hY : Group.IsSolvable Y) :
    ∃ W : Subgroup G, Group.IsSolvable W ∧ p ∣ Nat.card W ∧ Nat.card Y ∣ Nat.card W := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p N := Classical.arbitrary _
  let P := Q.toSubgroup.map N.subtype
  let L := normalizer (P : Set G)
  have hL : L ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top Q
  let f := QuotientGroup.mk' N
  have hu : Y ≤ L.map f := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup_of_normal_right.mp (hL.ge (mem_top x))
    refine ⟨z, hz, ?_⟩
    rw [map_mul, show QuotientGroup.mk' N w = 1 from
      MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hw), mul_one]
  obtain ⟨M, hM, hv, hs⟩ := lift_solvable f L Y hY hu
  have hP : Group.IsSolvable P := by
    have : Group.IsNilpotent Q.toSubgroup := Q.isPGroup'.isNilpotent
    let e := Q.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨M ⊔ P, solvable_sup M P hM hs hP, ?_, ?_⟩
  · apply dvd_trans _ (card_dvd_of_le (show P ≤ M ⊔ P from le_sup_right))
    dsimp only [P]
    rw [Subgroup.card_map_of_injective N.subtype_injective]
    exact Q.dvd_card_of_dvd_card hd
  · apply dvd_trans _ (card_dvd_of_le (show M ≤ M ⊔ P from le_sup_left))
    rw [← hv]
    exact Subgroup.card_map_dvd _ _

end SylowLift

section Simple

open Subgroup

variable {G : Type} [Group G]

private theorem simple_quot [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, ∃ _ : M.Normal, IsSimpleGroup (G ⧸ M) := by
  let X : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  obtain ⟨M, hm, hmax⟩ := (Set.toFinite X).exists_maximal
    (show X.Nonempty from ⟨⊥, normal_bot, bot_ne_top⟩)
  have hM : M.Normal := hm.1
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hm.2
  refine ⟨M, hM, IsSimpleGroup.mk ?_⟩
  intro U hu
  let f := QuotientGroup.mk' M
  have hk : f.ker = M := QuotientGroup.ker_mk' M
  have h : M ≤ U.comap f := hk.ge.trans (ker_le_comap f U)
  have he := map_comap_eq_self_of_surjective (show Function.Surjective f from
    QuotientGroup.mk'_surjective M) U
  rw [← he]
  by_cases htop : U.comap f = ⊤
  · right
    rw [htop, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M)
  · left
    apply (Subgroup.map_eq_bot_iff _).mpr
    rw [hk]
    exact hmax (show U.comap f ∈ X from ⟨by infer_instance, htop⟩) h

/-- A minimal nontrivial normal subgroup has the prime support of a simple
quotient. Use the diagonal map over the conjugates of the quotient map. -/
private theorem simple_support [Finite G] (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ N → N ≤ K) :
    ∃ M : Subgroup N, ∃ _ : M.Normal, IsSimpleGroup (N ⧸ M) ∧
      (Nat.card N).primeFactors ⊆ (Nat.card (N ⧸ M)).primeFactors := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨M, hn, hs⟩ := simple_quot (G := N)
  have hm : M ≠ ⊤ := QuotientGroup.nontrivial_iff.mp (by infer_instance)
  let θ := QuotientGroup.mk' M
  let a := MulAut.conjNormal (H := N)
  let F : N →* (G → N ⧸ M) := MonoidHom.pi (fun g : G => θ.comp (a g).toMonoidHom)
  have he (x : N) : x ∈ F.ker ↔ ∀ g : G, θ (a g x) = 1 := by
    rw [MonoidHom.mem_ker, funext_iff]
    rfl
  have hK : (F.ker.map N.subtype).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨a g x, (he _).mpr ?_, rfl⟩
    intro t
    simpa only [map_mul, MulAut.mul_apply] using (he x).mp hx (t * g)
  have hbot : F.ker.map N.subtype = ⊥ := by
    by_contra hd
    have hk := hmin _ hK hd (map_subtype_le _)
    apply hm (top_le_iff.mp _)
    intro x _
    obtain ⟨y, hy, hv⟩ := hk x.property
    have hyx : y = x := N.subtype_injective hv
    have hv' := (he y).mp hy 1
    rw [hyx, map_one, MulAut.one_apply] at hv'
    exact (QuotientGroup.eq_one_iff x).mp hv'
  have hi : Function.Injective F := F.ker_eq_bot_iff.mp
    (Subgroup.map_subtype_inj.mp (hbot.trans (map_bot N.subtype).symm))
  have h := Subgroup.card_dvd_of_injective F hi
  rw [Nat.card_fun] at h
  refine ⟨M, hn, hs, ?_⟩
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (hd.trans h), Nat.card_pos.ne'⟩

end Simple

section Induction

variable {G : Type} [Group G]

private theorem bounded_sub {n : ℕ} (N : Subgroup G) (h : ∀ g : G, orderOf g ≤ n)
    (x : N) : orderOf x ≤ n :=
  (orderOf_injective N.subtype N.subtype_injective x).symm.le.trans (h (N.subtype x))

private theorem bounded_quot [Finite G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (h : ∀ g : G, orderOf g ≤ n) (y : G ⧸ N) : orderOf y ≤ n := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  have hd : orderOf (QuotientGroup.mk' N x) ∣ orderOf x :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact (Nat.le_of_dvd (orderOf_pos x) hd).trans (h x)

end Induction

/-- Control the prime support of the whole group by the prime support of
one solvable subgroup times a bound for the simple sections. The subgroup
and quotient operations preserve the cap on element orders. -/
theorem charge (n : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∀ x : S, orderOf x ≤ n) →
      ((Nat.card S).primeFactors.card : ℝ) ≤ K)
    (G : Type) [Group G] [Finite G] (hG : ∀ x : G, orderOf x ≤ n) :
    ∃ U : Subgroup G, Group.IsSolvable U ∧
      ((Nat.card G).primeFactors.card : ℝ) ≤ ((Nat.card U).primeFactors.card : ℝ) * K := by
  classical
  suffices ht : ∀ m : ℕ, ∀ (T : Type) [Group T] [Finite T], Nat.card T = m →
      (∀ x : T, orderOf x ≤ n) → ∃ U : Subgroup T, Group.IsSolvable U ∧
        ((Nat.card T).primeFactors.card : ℝ) ≤ ((Nat.card U).primeFactors.card : ℝ) * K from
    ht _ G rfl hG
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T _ _ ht hc
    rcases subsingleton_or_nontrivial T with hT | hT
    · refine ⟨⊥, inferInstance, ?_⟩
      rw [show Nat.card T = 1 from Nat.card_eq_one_iff_unique.mpr ⟨hT, inferInstance⟩]
      simp
    let X : Set (Subgroup T) := {N | N.Normal ∧ N ≠ ⊥}
    obtain ⟨N, hm, hmin⟩ := (Set.toFinite X).exists_minimal
      (show X.Nonempty from ⟨⊤, Subgroup.normal_top, top_ne_bot⟩)
    have hN : N.Normal := hm.1
    have hne : N ≠ ⊥ := hm.2
    have hn := N.one_lt_card_iff_ne_bot.mpr hne
    have hcard : Nat.card (T ⧸ N) * Nat.card N = Nat.card T := N.index_mul_card
    have hlt : Nat.card (T ⧸ N) < m := by
      rw [← ht, ← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hn
    obtain ⟨Y, hY, hy⟩ := ih _ hlt (T ⧸ N) rfl (bounded_quot N hc)
    obtain ⟨p, hp, hopt⟩ : ∃ p, p ∈ (Nat.card N).primeFactors ∧
        (p ∈ (Nat.card (T ⧸ N)).primeFactors →
          (Nat.card N).primeFactors ⊆ (Nat.card (T ⧸ N)).primeFactors) := by
      by_cases h : (Nat.card N).primeFactors ⊆ (Nat.card (T ⧸ N)).primeFactors
      · obtain ⟨p, h1, h2⟩ := Nat.exists_prime_and_dvd hn.ne'
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨h1, h2, Nat.card_pos.ne'⟩, fun _ => h⟩
      · obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp h
        exact ⟨p, hp, fun h => (hnot h).elim⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨W, hW, hw, hdiv⟩ := add_prime N p hp hd Y hY
    refine ⟨W, hW, ?_⟩
    have hYW := Nat.primeFactors_mono hdiv Nat.card_pos.ne'
    rw [← hcard, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne']
    by_cases h : p ∈ (Nat.card (T ⧸ N)).primeFactors
    · rw [Finset.union_eq_left.mpr (hopt h)]
      exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hYW)) hK)
    have hy' : p ∉ (Nat.card Y).primeFactors :=
      fun hy' => h (Nat.primeFactors_mono Y.card_subgroup_dvd_card Nat.card_pos.ne' hy')
    have hw' := card_le_card (Finset.insert_subset
      (Nat.mem_primeFactors.mpr ⟨hp, hw, Nat.card_pos.ne'⟩) hYW)
    rw [card_insert_of_notMem hy'] at hw'
    obtain ⟨M, hnM, hs, hsub⟩ := simple_support N hne
      (fun _ ha hd hu => hmin (show _ ∈ X from ⟨ha, hd⟩) hu)
    have hk : ((Nat.card N).primeFactors.card : ℝ) ≤ K :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hb _ hs (bounded_quot M (bounded_sub N hc)))
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hy hk).trans ?_
    have hw'' : ((Nat.card Y).primeFactors.card : ℝ) + 1 ≤
        ((Nat.card W).primeFactors.card : ℝ) := by exact_mod_cast hw'
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hw'' hK

theorem main : H1 → H2 → H3 → OMA.R_mo_275054_R1.H3 := by
  intro count solvable simple ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (5 / ε)
  have hr' : 0 < r := by
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 5 / ε) hr)
  obtain ⟨L,hL⟩ := solvable r hr'
  obtain ⟨M,hM⟩ := simple r hr'
  refine ⟨max L M,?_⟩
  intro n hn h8 G _ _ _ hc
  obtain ⟨a,ha,sa⟩ := hL n ((le_max_left _ _).trans hn)
  obtain ⟨b,hb,sb⟩ := hM n ((le_max_right _ _).trans hn)
  have cap : ∀ g : G, orderOf g ≤ n := fun g => (mem_Icc.mp (hc g)).2
  obtain ⟨U,hu,hc'⟩ := charge n (b : ℝ) (by positivity)
    (fun S _ _ hs h => by exact_mod_cast sb S hs h) G cap
  let P := (Nat.card G).primeFactors
  have bound : P.card ≤ a*b := by
    have hu' := sa U hu (bounded_sub U cap)
    have h : P.card ≤ (Nat.card U).primeFactors.card * b := by exact_mod_cast hc'
    exact h.trans (Nat.mul_le_mul_right _ hu')
  have small : (r * (P.card+1)) ^ (4*r) ≤ n := by
    have aux : r * (P.card+1) ≤ (r*(a+1)) * (r*(b+1)) := by
      calc
        _ ≤ r * ((a+1)*(b+1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ ≤ r * ((a+1)*(b+1)) * r := Nat.le_mul_of_pos_right _ hr'
        _ = _ := by ring
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, show 4*r*2 = 8*r by omega, sq]
    refine (Nat.pow_le_pow_left aux _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul ha hb
  have result : r * (elementOrderSpectrum G).card ≤ 5*n := by
    apply count n r (by omega) hr' _ P _ _ _ small
    · intro m hm
      obtain ⟨g,_,rfl⟩ := mem_image.mp hm
      exact hc g
    · intro p hp
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have : Fact p.Prime := ⟨prime⟩
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p dvd
      exact ⟨prime.pos,hx ▸ cap x⟩
    · intro m hm p hp hd
      obtain ⟨g,_,rfl⟩ := mem_image.mp hm
      exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (orderOf_dvd_natCard g),Nat.card_pos.ne'⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr'
  have scaled : (r : ℝ) * (elementOrderSpectrum G).card ≤ 5 * n := by exact_mod_cast result
  unfold elementOrderDensity
  apply (div_lt_iff₀ hn').2
  apply lt_of_mul_lt_mul_left _ hr0.le
  exact scaled.trans_lt (by nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).1 hr) hn'])

end OMA.R_mo_275054_R1_H3_R2
