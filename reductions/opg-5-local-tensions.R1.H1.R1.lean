import OMAReductions.R_opg_5_local_tensions_R1
import Mathlib
/-!
The orientable branch via dual incidence. H1 asks for a directed incidence
presentation whose circulations annihilate contractible walks and include the
gradients. The latter certify the absence of bridges one edge at a time.
H2 is a modular five-flow problem, still conjectural.
H3 lifts a modular solution to bounded integer representatives while
preserving every residue. Loops in the auxiliary incidence graph are allowed.
-/
namespace OMA.R_opg_5_local_tensions_R1_H1_R1
open OMA.S_opg_5_local_tensions
open scoped Sym2

def H1 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Fintype E] (G : Embedding V E S),
    (¬ ∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g) →
    Function.Injective (fun e => s(G.src e,G.dst e)) → HasEdgeWidthAtLeast G c →
    (¬ ∃ f : V → Fin 5, ∀ e, f (G.src e) ≠ f (G.dst e)) →
    ∃ (m : ℕ) (s t : E → Fin m),
      let net := fun (w : E → ℤ) (v : Fin m) =>
      ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))
      (∀ f : V → ℤ, ∀ v, net (fun e => f (G.dst e) - f (G.src e)) v = 0) ∧
      ∀ w : E → ℤ, (∀ v, net w v = 0) →
        ∀ u (p : Walk G.src G.dst u u), IsContractible G p → p.height w = 0

def H2 : Prop :=
  ∀ (m : ℕ) (E : Type) [Fintype E] (s t : E → Fin m),
    let net := fun (w : E → ℤ) (v : Fin m) =>
      ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))
    (∀ e : E, ∃ w : E → ℤ, w e ≠ 0 ∧ ∀ v, net w v = 0) →
    ∃ w : E → ℤ, (∀ e, 0 < |w e| ∧ |w e| < 5) ∧ ∀ v, 5 ∣ net w v

def H3 : Prop :=
  ∀ (m : ℕ) (E : Type) [Fintype E] (s t : E → Fin m),
    let net := fun (w : E → ℤ) (v : Fin m) =>
      ∑ e, ((if s e = v then w e else 0) - (if t e = v then w e else 0))
    ∀ w : E → ℤ, (∀ e, 0 < |w e| ∧ |w e| < 5) → (∀ v, 5 ∣ net w v) →
    ∃ z : E → ℤ, (∀ e, 0 < |z e| ∧ |z e| < 5 ∧ z e ≡ w e [ZMOD 5]) ∧
      ∀ v, net z v = 0

theorem main : H1 → H2 → H3 → OMA.R_opg_5_local_tensions_R1.H1 := by
  classical
  rintro ⟨c,dual⟩ modFive lift
  refine ⟨c,?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ht hs hw hn
  letI := Fintype.ofFinite E
  obtain ⟨m,s,t,grad,faces⟩ := dual S V E G ht hs hw hn
  have found := modFive m E s t (by
    intro e
    let f : V → ℤ := fun v => if v = G.src e then 1 else 0
    refine ⟨fun a => f (G.dst a) - f (G.src a),?_,grad f⟩
    simp [f,(G.loopless e).symm])
  obtain ⟨w,range,div⟩ := found
  obtain ⟨z,bounds,zero⟩ := lift m E s t w range div
  intro count _ base tests nulls
  exact ⟨z,fun e => ⟨(bounds e).1,(bounds e).2.1⟩,fun i => faces z zero _ _ (nulls i)⟩

end OMA.R_opg_5_local_tensions_R1_H1_R1
