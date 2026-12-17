import OMAReductions.R_BusyBeaver_BB_5_R1_H2_R1

/-! For 1RB followed by a return to A, the first genuinely new
state can only be reached on A1 or B1. The latter is read in
just six of the sixteen left-return cases where A1 stays in A,B.
If there is no such exit, a halting run takes at most six steps. -/

namespace OMA.R_BusyBeaver_BB_5_R1_H2_R1_H1_R1

open Turing Turing.BusyBeaver BusyBeaver

def H1 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (b : Fin 2) (d : Dir),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    M 1 0 = some (some 0, Stmt.write b d) →
    (d = Dir.left → ∀ q s, M 0 1 = some (some q,s) → q=0 ∨ q=1) →
    (d = Dir.left →
      (M 0 1 = some (some 0, Stmt.write 1 Dir.left) ∨
        (b=1 ∧ ∃ s, M 0 1 = some (some 1,s))) →
      ∀ q s, M 1 1 = some (some q,s) → q=0 ∨ q=1) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 6

/-- Eight ways to enter C at step three. -/
def H2 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (b : Fin 2) (s : Stmt (Fin 2)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    M 1 0 = some (some 0, Stmt.write b Dir.left) →
    M 0 1 = some (some 2,s) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- Twenty-four ways to first enter C at B1. -/
def H3 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)) (b : Fin 2) (s : Stmt (Fin 2)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    M 1 0 = some (some 0, Stmt.write b Dir.left) →
    (M 0 1 = some (some 0, Stmt.write 1 Dir.left) ∨
      (b=1 ∧ ∃ t, M 0 1 = some (some 1,t))) →
    M 1 1 = some (some 2,s) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

-- Source: reductions/BusyBeaver.BB_5.R1.H2.R1.lean, BB5Branch1RB.perm_states.
lemma perm_states (M : Machine (Fin 2) (Fin 5)) (e : Equiv.Perm (Fin 5)) (he0 : e 0 = 0) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      (∀ q t, M' q t = (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)) ∧
      (M'.IsHalting ↔ M.IsHalting) ∧
      M'.haltingNumber = M.haltingNumber := by
  let conf (s : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) := ⟨s.q.map e, s.tape⟩
  let M' : Machine (Fin 2) (Fin 5) := fun q t =>
    (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)
  have step (s : Cfg (Fin 2) (Fin 5)) : M'.step (conf s) = (M.step s).map conf := by
    obtain ⟨q, T⟩ := s
    cases q with
    | none => rfl
    | some q =>
      simp only [Machine.step, conf, Option.map_some, M', Equiv.symm_apply_apply]
      cases hM : M q T.head with
      | none => rfl
      | some z =>
        obtain ⟨q', ⟨a, d⟩⟩ := z
        rfl
  have start : conf (Machine.init []) = Machine.init [] := by
    simp [conf, Machine.init, he0]
  have trace (k : ℕ) : M'.multiStep (Machine.init []) k = (M.multiStep (Machine.init []) k).map conf := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases he : M.multiStep (Machine.init []) k with
      | none => rfl
      | some s => exact step s
  have stops (k : ℕ) : M'.HaltsAfter (Machine.init []) k ↔ M.HaltsAfter (Machine.init []) k := by
    simp only [Machine.HaltsAfter, trace, Option.map_eq_none_iff]
  refine ⟨M', fun _ _ => rfl, ?_, ?_⟩
  · simp only [Machine.isHalting_iff_exists_haltsAt, stops]
  · unfold Machine.haltingNumber
    congr 1
    ext x
    constructor <;> rintro ⟨k, hk, rfl⟩
    · exact ⟨k, (stops k).mp hk, rfl⟩
    · exact ⟨k, (stops k).mpr hk, rfl⟩

lemma relabel {M : Machine (Fin 2) (Fin 5)} {q : Fin 5} {b : Fin 2}
    (h0 : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (h1 : M 1 0 = some (some 0, Stmt.write b Dir.left))
    (hn : ¬ (q=0 ∨ q=1)) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      M' 0 0 = some (some 1, Stmt.write 1 Dir.right) ∧
      M' 1 0 = some (some 0, Stmt.write b Dir.left) ∧
      (∀ i : Fin 5, i=0 ∨ i=1 → ∀ s, M i 1 = some (some q,s) → M' i 1 = some (some 2,s)) ∧
      (∀ i : Fin 5, i=0 ∨ i=1 → ∀ s, M 0 1 = some (some i,s) → M' 0 1 = some (some i,s)) ∧
      (M'.IsHalting ↔ M.IsHalting) ∧ M'.haltingNumber = M.haltingNumber := by
  let e := Equiv.swap (2:Fin 5) q
  have ez : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide)
    (fun h => hn (Or.inl h.symm))
  have eo : e 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide)
    (fun h => hn (Or.inr h.symm))
  have sz : e.symm 0 = 0 := e.symm_apply_eq.mpr ez.symm
  have so : e.symm 1 = 1 := e.symm_apply_eq.mpr eo.symm
  obtain ⟨M',hh,hu,hv⟩ := perm_states M e ez
  refine ⟨M',?_,?_,?_,?_,hu,hv⟩
  · rw [hh,sz,h0];simp [eo]
  · rw [hh,so,h1];simp [ez]
  · rintro i (rfl|rfl) s hs
    · rw [hh,sz,hs];simp [e]
    · rw [hh,so,hs];simp [e]
  · rintro i (rfl|rfl) s hs <;> rw [hh,sz,hs] <;> simp [ez,eo]

theorem main : H1 → H2 → H3 → OMA.R_BusyBeaver_BB_5_R1_H2_R1.H1 := by
  rintro quick first second M h0 ⟨b,d,h1⟩ hhalt k hk
  by_contra hlarge
  suffices hh : k ≤ 6 by omega
  apply quick M b d h0 h1 _ _ hhalt k hk
  · intro hd q s hs
    subst d
    by_contra hn
    obtain ⟨M',ha,hb,hc,_,hu,hv⟩ := relabel h0 h1 hn
    exact hlarge (first M' b s ha hb (hc _ (Or.inl rfl) s hs) (hu.mpr hhalt) k (hv.trans hk))
  · intro hd ht q s hs
    subst d
    by_contra hn
    obtain ⟨M',ha,hb,hc,hd,hu,hv⟩ := relabel h0 h1 hn
    apply hlarge
    apply second M' b s ha hb _ (hc _ (Or.inr rfl) s hs) (hu.mpr hhalt) k (hv.trans hk)
    rcases ht with h|⟨he,t,h⟩
    · exact Or.inl (hd _ (Or.inl rfl) _ h)
    · exact Or.inr ⟨he,t,hd _ (Or.inr rfl) t h⟩

end OMA.R_BusyBeaver_BB_5_R1_H2_R1_H1_R1
