import OMAReductions.R_oeis_a205510_R1_H1_R1
import Mathlib

namespace TwinPeriod
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c4f4b40419604e2febe43a4b5c9c5afc776927d/reductions/Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H2.R2.lean#L161-L188 (via LTS Wiki)
theorem affine_residue_count {P M : ℕ} (pos : 0<P) (cop : P.Coprime M)
    (shift : ℕ) (R : Finset ℕ) (sub : R⊆range P) :
    ((range P).filter (fun t => (M*t+shift)%P∈R)).card = R.card := by
  let f := fun t : ℕ => (M*t+shift)%P
  have inj : Set.InjOn f ((range P) : Set ℕ) := by
    intro t ht u hu eq
    have same : M*t+shift ≡ M*u+shift [MOD P] := eq
    have bare := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' shift same)
    change t%P=u%P at bare
    simpa only [Nat.mod_eq_of_lt (mem_range.mp ht),Nat.mod_eq_of_lt (mem_range.mp hu)] using bare
  have covered : (range P).image f=range P := Finset.eq_of_subset_of_card_le (by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.mod_lt _ pos)) (by rw [Finset.card_image_of_injOn inj])
  let E := (range P).filter (fun t => f t∈R)
  have matchR : E.image f=R := by
    ext r
    constructor
    · intro hr
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp ht).2
    · intro hr
      have present : r∈(range P).image f := by rw [covered]; exact sub hr
      obtain ⟨t,ht,eq⟩ := mem_image.mp present
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,eq ▸ hr⟩,eq⟩
  have injE : Set.InjOn f (E : Set ℕ) := inj.mono (fun _ h => (mem_filter.mp h).1)
  change E.card=R.card
  rw [←Finset.card_image_of_injOn injE,matchR]


lemma localCount (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((range p).filter (fun m => ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3)).card = p-2 := by
  have hc : p.Coprime 4 := by
    have hh := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 2 from fun h => (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hh.pow_right 2
  have one (a : ℕ) : ((range p).filter (fun m => p ∣ 4*m+a)).card = 1 := by
    have aux := affine_residue_count hp.pos hc a {0}
      (singleton_subset_iff.mpr (mem_range.mpr hp.pos))
    simpa only [mem_singleton,← Nat.dvd_iff_mod_eq_zero,card_singleton] using aux
  let A := (range p).filter (fun m => p ∣ 4*m+1)
  let B := (range p).filter (fun m => p ∣ 4*m+3)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro m h1 h2
    have h := Nat.dvd_sub (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [show 4*m+3-(4*m+1)=2 by omega] at h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have he : (range p).filter (fun m => ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3) = range p \ (A ∪ B) := by
    ext x
    simp only [A,B,mem_sdiff,mem_union,mem_filter]
    tauto
  have hu : A ∪ B ⊆ range p := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [he,card_sdiff_of_subset hu,card_union_of_disjoint hd,card_range]
  unfold A B
  rw [one,one]

lemma pairCount {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v)
    {A B : Finset ℕ} (ha : A ⊆ range u) (hb : B ⊆ range v) :
    ((range (u*v)).filter (fun i => i%u ∈ A ∧ i%v ∈ B)).card = A.card*B.card := by
  rw [← card_product]
  let f (i : ℕ) := (i%u,i%v)
  have hinj : Set.InjOn f (↑(range (u*v)) : Set ℕ) := by
    intro x hx y hy he
    have hxy : x ≡ y [MOD u*v] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hxy.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hfull : (range (u*v)).image f = range u ×ˢ range v := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu),mem_range.mpr (Nat.mod_lt _ hv)⟩
    · rw [card_image_of_injOn hinj,card_product,card_range,card_range,card_range]
  rw [← card_image_of_injOn (f := f) (hinj.mono (show
    (↑((range (u*v)).filter (fun i => i%u ∈ A ∧ i%v ∈ B)) : Set ℕ) ⊆ ↑(range (u*v))
    from fun _ h => (mem_filter.mp h).1))]
  apply congrArg Finset.card
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (mem_filter.mp hx).2
  · intro h
    have hz : z ∈ (range (u*v)).image f := by
      rw [hfull]
      exact mem_product.mpr ⟨ha (mem_product.mp h).1,hb (mem_product.mp h).2⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mem_product.mp h⟩,rfl⟩

lemma rem (x M p : ℕ) (hd : p ∣ M) :
    (¬ p ∣ 4*(x%M)+1 ∧ ¬ p ∣ 4*(x%M)+3) ↔ (¬ p ∣ 4*x+1 ∧ ¬ p ∣ 4*x+3) := by
  have h := ((show x%M ≡ x [MOD M] from Nat.mod_mod _ _).of_dvd hd).mul_left 4
  have e (i : ℕ) : p ∣ 4*(x%M)+i ↔ p ∣ 4*x+i := by
    rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun g => (h.add_right i).symm.trans g,fun g => (h.add_right i).trans g⟩
  rw [e,e]

theorem period (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    ((range (∏ p ∈ s,p)).filter (fun m => ∀ p ∈ s,
      ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3)).card = ∏ p ∈ s, (p-2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hpp,hp3⟩ := hs p (mem_insert_self _ _)
    have hS (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    let M := ∏ q ∈ s,q
    have hm : 0 < M := prod_pos (fun q hq => (hS q hq).1.pos)
    have hcop : p.Coprime M := Nat.coprime_prod_right_iff.mpr fun q hq =>
      hpp.coprime_iff_not_dvd.mpr fun h =>
        hp (((Nat.prime_dvd_prime_iff_eq hpp (hS q hq).1).mp h).symm ▸ hq)
    rw [prod_insert hp,prod_insert hp,← localCount p hpp hp3,← ih hS,
      ← pairCount hpp.pos hm hcop (filter_subset _ _) (filter_subset _ _)]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,mem_range,forall_mem_insert,rem i p p (dvd_refl _)]
    have e : (∀ q ∈ s, ¬ q ∣ 4*(i%M)+1 ∧ ¬ q ∣ 4*(i%M)+3) ↔
        (∀ q ∈ s, ¬ q ∣ 4*i+1 ∧ ¬ q ∣ 4*i+3) := by
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      exact rem i M q (dvd_prod_of_mem (fun q => q) hq)
    simp only [M] at e
    rw [e]
    have h1 := Nat.mod_lt i hpp.pos
    have h2 := Nat.mod_lt i hm
    unfold M at h2
    tauto

end TwinPeriod

theorem OMA.solution : OMA.R_oeis_a205510_R1_H1_R1.H1 := TwinPeriod.period

