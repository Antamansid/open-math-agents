import OMAReductions.R_opg_diagonal_ramsey_numbers_R2_H2_R1
import Mathlib

/-! A consecutive-ratio bound and interpolation criterion for Ramsey tripling. -/

namespace RamseyStep
open SimpleGraph Filter Finset

open OMA.S_opg_diagonal_ramsey_numbers

def Holds (a b n : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n), completeGraph (Fin a) ⊑ C ∨ completeGraph (Fin b) ⊑ Cᶜ

theorem flip {a b n : ℕ} (h : Holds a b n) : Holds b a n := by
  intro G
  simpa using (h Gᶜ).symm

theorem extend {a b n m : ℕ} (h : Holds a (b+1) n)
    (G : SimpleGraph (Fin m)) (x : Fin m) (S : Finset (Fin m))
    (hs : n ≤ S.card) (hadj : ∀ y ∈ S, G.Adj x y) :
    completeGraph (Fin (a+1)) ⊑ G ∨ completeGraph (Fin (b+1)) ⊑ Gᶜ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let f := e.trans (Function.Embedding.subtype (· ∈ S))
  let emb := SimpleGraph.Embedding.comap f G
  rcases h (G.comap f) with yes|no
  · left
    rw [← not_cliqueFree_iff_top_isContained] at yes ⊢
    obtain ⟨t,ht⟩ := not_forall_not.mp yes
    have hc : G.IsNClique a (t.map f) := by
      refine ⟨?_,by rw [card_map,ht.card_eq]⟩
      intro u hu v hv hne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact ht.1 hi hj (mt (congrArg f) hne)
    intro free
    apply free _ (hc.insert (a := x) ?_)
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact hadj _ (e i).2
  exact Or.inr (no.trans ((Embedding.complEquiv (G := G.comap f) (H := G)).toFun emb).isContained)

theorem step {a b n m : ℕ} (h : Holds a (b+1) n) (k : Holds (a+1) b m)
    (hn : 0 < n+m) : Holds (a+1) (b+1) (n+m) := by
  classical
  intro G
  let x : Fin (n+m) := ⟨0,hn⟩
  let s := univ.erase x
  have he : s.card = n+m-1 := by simp [s]
  have hc := card_filter_add_card_filter_not (s := s) (G.Adj x)
  by_cases hh : n ≤ (s.filter (G.Adj x)).card
  · exact extend h G x _ hh (fun y hy => (mem_filter.mp hy).2)
  have ha : m ≤ (s.filter (fun y => ¬ G.Adj x y)).card := by omega
  have hy : ∀ y ∈ s.filter (fun y => ¬ G.Adj x y), Gᶜ.Adj x y := by
    intro y h
    obtain ⟨hy,hxy⟩ := mem_filter.mp h
    exact (compl_adj G x y).mpr ⟨(mem_erase.mp hy).1.symm,hxy⟩
  simpa using (extend (flip k) Gᶜ x _ ha hy).symm

theorem smaller {i k N : ℕ} (h : Holds k k N) (hi : i ≤ k) : Holds i k N := by
  intro G
  have e := (Embedding.completeGraph (Fin.castLEEmb hi)).isContained
  exact (h G).imp e.trans id

theorem positive {k N : ℕ} (hk : 0 < k) (h : Holds k k N) : 0 < N := by
  by_contra! hz
  obtain rfl : N = 0 := by omega
  rcases h ⊥ with e|e <;> obtain ⟨f⟩ := e <;> exact Fin.elim0 (f ⟨0,hk⟩)

theorem grow {k N : ℕ} (hk : 0 < k) (h : Holds k k N) :
    Holds (k+1) (k+1) (2*k*N) := by
  have hn := positive hk h
  have side (i : ℕ) (hi : i ≤ k) : Holds i (k+1) (i*N) := by
    induction i with
    | zero =>
      intro G
      left
      apply (not_cliqueFree_iff_top_isContained 0).mp
      exact fun hf => hf ∅ (isNClique_empty.mpr rfl)
    | succ i ih =>
      rw [Nat.succ_mul]
      exact step (ih (by omega)) (smaller h hi) (by omega)
  rw [show 2*k*N = k*N + k*N by ring]
  exact step (side k le_rfl) (flip (side k le_rfl)) (by positivity)

theorem at_diag (n : ℕ) (hn : 0 < n) :
    Holds n n (diagonalRamsey n) := by
  have aux : ∃ N, Holds n n N := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨1,fun G => Or.inl ?_⟩
      apply (not_cliqueFree_iff_top_isContained 1).mp
      exact fun hf => hf {0} (isNClique_singleton.mpr rfl)
    | succ n hn ih =>
      obtain ⟨N,hN⟩ := ih
      exact ⟨_,grow hn hN⟩
  exact Nat.sInf_mem (s := {N | Holds n n N}) aux

theorem pos (n : ℕ) (hn : 0 < n) : 0 < diagonalRamsey n := positive hn (at_diag n hn)

theorem mono {i k : ℕ} (hi : i ≤ k) (hk : 0 < k) : diagonalRamsey i ≤ diagonalRamsey k := by
  have e := (Embedding.completeGraph (Fin.castLEEmb hi)).isContained
  exact Nat.sInf_le (s := {N | Holds i i N}) fun G => (at_diag k hk G).imp e.trans e.trans

theorem ratio (n : ℕ) (hn : 0 < n) :
    diagonalRamsey (n+1) ≤ 2*n*diagonalRamsey n :=
  Nat.sInf_le (s := {N | Holds (n+1) (n+1) N}) (grow hn (at_diag n hn))

theorem window (n m : ℕ) (hn : 0 < n) (ha : n ≤ m) (hb : m ≤ 2*n) :
    0 < diagonalRamsey n ∧
    diagonalRamsey (3*n) ≤ diagonalRamsey (3*m) ∧
    diagonalRamsey m ≤ (4*n)^(m-n) * diagonalRamsey n := by
  refine ⟨pos n hn,mono (Nat.mul_le_mul_left _ ha) (by omega),?_⟩
  induction m, ha using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m+1-n = m-n+1 by omega, pow_succ', mul_assoc]
    exact (ratio m (by omega)).trans (Nat.mul_le_mul (by omega) (ih (by omega)))

end RamseyStep

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R2_H2_R1.H1 := RamseyStep.window
