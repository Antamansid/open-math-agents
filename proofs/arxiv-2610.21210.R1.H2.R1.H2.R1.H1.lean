import OMAReductions.R_arxiv_2610_21210_R1_H2_R1_H2_R1

/-! Exit matching by choosing the last vertex of a run of each color on a deleted cycle. -/
namespace ExitMatching
open OMA.S_arxiv_2610_21210 SimpleGraph OMA.R_arxiv_2610_21210_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21f6cc9441aa428069509c7f500b030f78fd7354/reductions/arxiv-2610.21210.R1.H2.R1.lean#L184-L255 (via LTS Wiki)
private lemma exists_deleted_cycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n) :
    ∃ u : Fin (n - 1) → Fin n,
      Function.Injective u ∧
      (∀ i, u i ≠ v) ∧
      (∀ w, w ≠ v → ∃ i, u i = w) ∧
      (∀ i : Fin (n - 1), G.Adj (u i) (u ⟨(i.1 + 1) % (n - 1), Nat.mod_lt _ (by have := h.1; omega)⟩)) := by
  have h4 := h.1
  obtain ⟨x, hxv, -⟩ := exists_ne_ne h4 v v
  obtain ⟨y, hyv, hyx⟩ := exists_ne_ne h4 v x
  have : Nontrivial ↥{w : Fin n | w ≠ v} :=
    ⟨⟨⟨x, hxv⟩, ⟨y, hyv⟩, fun heq => hyx (congrArg Subtype.val heq).symm⟩⟩
  obtain ⟨c, hc⟩ := (h.2.2 v).exists_isHamiltonianCycle (⟨x, hxv⟩ : ↥{w : Fin n | w ≠ v})
  have hcard : Fintype.card ↥{w : Fin n | w ≠ v} = n - 1 := by
    have heq : Fintype.card ↥{w : Fin n | w ≠ v} = Fintype.card {w : Fin n // ¬ w = v} := rfl
    rw [heq, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  have htail_eq : c.tail.support = c.support.tail := by
    cases c with
    | nil => exact absurd Walk.Nil.nil hc.isCycle.not_nil
    | cons _ _ => simp [Walk.tail, Walk.drop, Walk.support_cons, Walk.support_copy]
  have htail_nodup : c.support.tail.Nodup := hc.isCycle.support_nodup
  have hmem_all : ∀ w : ↥{z : Fin n | z ≠ v}, w ∈ c.support.tail := by
    intro w
    have hmem : w ∈ c.tail.support := hc.isHamiltonian_tail.mem_support w
    rwa [htail_eq] at hmem
  have htoF : c.support.tail.toFinset = Finset.univ := by
    ext w
    simp [hmem_all w]
  have htail_len : c.support.tail.length = n - 1 := by
    have h1 := List.toFinset_card_of_nodup htail_nodup
    rw [htoF, Finset.card_univ, hcard] at h1
    exact h1.symm
  have hclen : c.length = n - 1 := by
    have h1 := c.length_support
    have h2 : c.support.tail.length + 1 = c.support.length := by
      cases hs : c.support with
      | nil => exact absurd hs c.support_ne_nil
      | cons _ _ => simp
    omega
  let u : Fin (n - 1) → Fin n := fun i => (c.getVert i.1).1
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hget : c.getVert i.1 = c.getVert j.1 := Subtype.ext hij
    have hval := hc.isCycle.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
      (show j.1 ≤ c.length - 1 by omega) hget
    exact Fin.ext hval
  · intro i
    exact (c.getVert i.1).2
  · intro w hw
    obtain ⟨m, hm, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp
      (hc.mem_support (⟨w, hw⟩ : ↥{z : Fin n | z ≠ v}))
    by_cases hml : m = c.length
    · refine ⟨⟨0, by omega⟩, ?_⟩
      subst hml
      have h0 : c.getVert 0 = c.getVert c.length := by
        rw [Walk.getVert_zero, Walk.getVert_length]
      exact congrArg Subtype.val (h0.trans hm)
    · refine ⟨⟨m, by omega⟩, congrArg Subtype.val hm⟩
  · intro i
    by_cases hi : i.1 + 1 < n - 1
    · have hmod : (i.1 + 1) % (n - 1) = i.1 + 1 := Nat.mod_eq_of_lt hi
      have hadj := induce_adj.1 (c.adj_getVert_succ (show i.1 < c.length by omega))
      simpa [u, hmod] using hadj
    · have hi_eq : i.1 + 1 = n - 1 := by omega
      have hmod : (i.1 + 1) % (n - 1) = 0 := by rw [hi_eq, Nat.mod_self]
      have hadj := induce_adj.1 (c.adj_getVert_succ (show i.1 < c.length by omega))
      have hwrap : c.getVert (i.1 + 1) = c.getVert 0 := by
        calc c.getVert (i.1 + 1) = c.getVert c.length := by rw [hi_eq, hclen]
          _ = ⟨x, hxv⟩ := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
      simpa [u, hmod, hwrap] using hadj

open Finset
def next {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val+1)%m,Nat.mod_lt _ hm⟩

theorem next_inj {m : ℕ} (hm : 0 < m) : Function.Injective (next hm) := by
  intro i j h
  have E : (i.val+1)%m = (j.val+1)%m := congrArg Fin.val h
  have eq (a : Fin m) : (a.val+1)%m = if a.val+1=m then 0 else a.val+1 := by
    split
    · rename_i h; rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [eq,eq] at E
  exact Fin.ext (by split_ifs at E <;> omega)

theorem leave {m : ℕ} (hm : 0 < m) (P : Fin m → Prop)
    (yes : ∃ i, P i) (no : ∃ j, ¬ P j) : ∃ i, P i ∧ ¬ P (next hm i) := by
  by_contra! h
  obtain ⟨i,hi⟩ := yes
  obtain ⟨j,hj⟩ := no
  have all (t : ℕ) : P ⟨(i.val+t)%m,Nat.mod_lt _ hm⟩ := by
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ t ih =>
      have step := h _ ih
      have E : next hm ⟨(i.val+t)%m,Nat.mod_lt _ hm⟩ =
          ⟨(i.val+t.succ)%m,Nat.mod_lt _ hm⟩ := by
        apply Fin.ext
        simp [next, Nat.mod_add_mod,Nat.add_assoc]
      rwa [E] at step
  have e : (⟨(i.val+(m+j.val-i.val))%m,Nat.mod_lt _ hm⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp
    rw [show i.val+(m+j.val-i.val)=m+j.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]
  exact hj (e ▸ all (m+j.val-i.val))

theorem matching : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsHypohamiltonian G →
    ∀ (S : Finset (Fin n)) (v : Fin n), v ∈ S → 2 ≤ S.card →
    ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
      (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) →
      ∃ g : α → Fin n, Function.Injective g ∧
        ∀ a, g a ∈ S ∧ g a ≠ v ∧ ∃ x ∉ S, c x = a ∧ G.Adj x (g a) := by
  classical
  intro n G h S v hv size α _ c onto sep
  have m : 0 < n-1 := by have := h.1; omega
  obtain ⟨u,inj,ne,sur,adj⟩ := exists_deleted_cycle h v
  obtain ⟨z,hz,hzv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset (Fin n)).card < S.card by simp; omega)
  obtain ⟨j,rfl⟩ := sur z (by simpa using hzv)
  have pick (a : α) : ∃ i, u i ∉ S ∧ c (u i) = a ∧ u (next m i) ∈ S := by
    obtain ⟨x,hx,he⟩ := onto a
    obtain ⟨i,rfl⟩ := sur x (by rintro rfl; contradiction)
    obtain ⟨l,⟨hl,el⟩,exit⟩ := leave m (fun t => u t ∉ S ∧ c (u t) = a)
      ⟨i,hx,he⟩ ⟨j,fun H => H.1 hz⟩
    refine ⟨l,hl,el,?_⟩
    by_contra hn
    exact exit ⟨hn,(sep _ hl _ hn (adj l)).symm.trans el⟩
  choose i hi he hout using pick
  refine ⟨fun a => u (next m (i a)),?_,fun a => ⟨hout a,ne _,u (i a),hi a,he a,adj _⟩⟩
  intro a b hab
  exact (he a).symm.trans ((congrArg (fun l => c (u l)) (next_inj m (inj hab))).trans (he b))
end ExitMatching

theorem OMA.solution : OMA.R_arxiv_2610_21210_R1_H2_R1_H2_R1.H1 := ExitMatching.matching
