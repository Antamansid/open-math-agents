import OMAReductions.R_mo_454454_R1_H2_R1
import Mathlib

/-! Positive parity correction. Along a swap path, adjacent local
representatives agree except on at most two controlled points.
A common left multiplier undoing one of the representatives on the
controlled points turns both into short words of small support. -/
namespace PositiveMoves
open OMA.S_mo_454454
open Equiv.Perm Finset

theorem adjust (n m : ℕ) (S : Set (Perm n)) (le : m ≤ n) (tr : TupleTransitive m S)
    (σ : Perm n) (mem : σ ∈ Subgroup.closure S) :
    ∃ (w : List (Perm n)) (τ : Perm n),
      (∀ a ∈ w, a ∈ S) ∧ w.length ≤ 3 ∧ w.prod * τ = σ ∧
      sign τ = 1 ∧ τ.support.card ≤ n-m+2 := by
  let u := Fin.castLEEmb le
  let D := (univ.map u)ᶜ
  have card : D.card = n-m := by simp [D,card_compl]
  have atD (x : Fin n) (h : x ∉ D) : ∃ i, u i=x := by simpa [D] using h
  obtain ⟨a,ha,app⟩ := tr u (u.trans σ.toEmbedding)
  let r := a⁻¹ * σ
  have sr : r.support ⊆ D := by
    intro x hx
    by_contra v
    obtain ⟨i,rfl⟩ := atD _ v
    have e : a (u i)=σ (u i) := app i
    exact (mem_support.mp hx) (by simp [r,← e])
  by_cases even : sign r = 1
  · exact ⟨[a],r,by simpa using ha,by simp,by simp [r],even,(card_le_card sr).trans (by omega)⟩
  have oddWord : ∃ (w : List (Perm n)) (E : Finset (Fin n)),
      (∀ b ∈ w, b ∈ S) ∧ w.length ≤ 2 ∧ D ⊆ E ∧
      E.card ≤ n-m+2 ∧ w.prod.support ⊆ E ∧ sign w.prod ≠ 1 := by
    by_contra no
    have short (w : List (Perm n)) (E : Finset (Fin n))
        (good : ∀ b ∈ w, b ∈ S) (len : w.length ≤ 2) (de : D ⊆ E)
        (small : E.card ≤ n-m+2) (fix : ∀ z, z ∉ E → w.prod z = z) : sign w.prod = 1 := by
      by_contra h
      exact no ⟨w,E,good,len,de,small,fun z hz => Classical.byContradiction
        (fun v => (mem_support.mp hz) (fix z v)),h⟩
    have all (p : Perm n) : ∀ b ∈ S, (∀ i, b (u i)=p (u i)) → sign b = 1 := by
      induction p using Equiv.Perm.swap_induction_on' with
      | one =>
        intro b hb e
        have h := short [b] D (by simpa using hb) (by simp) (by exact le_rfl) (by omega)
          (by
            intro z hz
            obtain ⟨i,rfl⟩ := atD _ hz
            simpa using e i)
        simpa using h
      | mul_swap p x y ne ih =>
        intro b hb e
        obtain ⟨c,hc,ec⟩ := tr u (u.trans p.toEmbedding)
        have sc := ih c hc ec
        obtain ⟨l,hl,el⟩ := tr (u.trans p.toEmbedding) u
        have undo (i : Fin m) : l (p (u i)) = u i := el i
        have first := short [l,c] D (by simp [hl,hc]) (by simp) (by exact le_rfl) (by omega)
          (by
            intro z hz
            obtain ⟨i,rfl⟩ := atD _ hz
            have hh : c (u i)=p (u i) := ec i
            simpa [hh] using undo i)
        have sl : sign l = 1 := by simpa [sc] using first
        have second := short [l,b] (insert x (insert y D)) (by simp [hl,hb])
          (by simp) (by intro z hz; simp [hz]) (by
            have := card_insert_le x (insert y D)
            have := card_insert_le y D
            omega) (by
            intro z hz
            simp only [mem_insert,not_or] at hz
            obtain ⟨i,rfl⟩ := atD _ hz.2.2
            rw [List.prod_cons,List.prod_singleton,mul_apply,e,mul_apply,
              Equiv.swap_apply_of_ne_of_ne hz.1 hz.2.1,undo])
        simpa [sl] using second
    have sub : Subgroup.closure S ≤ alternatingGroup (Fin n) :=
      (Subgroup.closure_le _).mpr (fun b hb => mem_alternatingGroup.mpr (all b b hb (fun _ => rfl)))
    have ss := mem_alternatingGroup.mp (sub mem)
    have sa := all a a ha (fun _ => rfl)
    exact even (by simp [r,sa,ss])
  obtain ⟨w,E,good,len,de,small,sup,odd⟩ := oddWord
  refine ⟨a::w,w.prod⁻¹*r,?_,by simp;omega,by simp [r],?_,?_⟩
  · intro b h
    rcases List.mem_cons.mp h with rfl|u
    · exact ha
    exact good _ u
  · have h := (Int.units_eq_one_or _).resolve_left odd
    have j := (Int.units_eq_one_or _).resolve_left even
    simp [h,j]
  · have bound := support_mul_le w.prod⁻¹ r
    rw [support_inv] at bound
    exact (card_le_card (bound.trans (sup_le sup (sr.trans de)))).trans small

end PositiveMoves

theorem OMA.solution : OMA.R_mo_454454_R1_H2_R1.H1 := by
  exact PositiveMoves.adjust

