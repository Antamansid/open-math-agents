import OMAReductions.R_Erdos743_erdos_743_R1_H2_R1_H1_R1
import Mathlib

/-! Extend a packing by replacing its top path on m vertices with
a spanning path and a star of order m. Shift all old vertices by
one and use vertex zero as the star center and the new path endpoint.
The star omits precisely the old path endpoint used by the new edge. -/

open Erdos743 SimpleGraph

namespace Penultimate
variable {m : ℕ}

lemma zero_ne (i : Fin m) : (0 : Fin (m+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm

def tip (f : Fin m → Fin m) (i : Fin (m+1)) : Fin (m+1) :=
  Fin.cases 0 (fun j => (f j).succ) i

lemma tip_inj {f : Fin m → Fin m} (hf : Function.Injective f) :
    Function.Injective (tip f) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [tip,Fin.succ_ne_zero,zero_ne,hf.eq_iff]

def rays [NeZero m] (f : Fin m → Fin m) (c i : Fin m) : Fin (m+1) :=
  if i = c then 0 else (f (Equiv.swap c 0 i)).succ

lemma rays_inj [NeZero m] {f : Fin m → Fin m} (hf : Function.Injective f) (c : Fin m) :
    Function.Injective (rays f c) := by
  intro i j
  by_cases hi : i = c <;> by_cases hj : j = c <;>
    simp [rays,hi,hj,Fin.succ_ne_zero,zero_ne,hf.eq_iff]

lemma rays_clear [NeZero m] {f : Fin m → Fin m} (hf : Function.Injective f)
    (c i : Fin m) : rays f c i ≠ (f 0).succ := by
  unfold rays
  split
  · exact (Fin.succ_ne_zero _).symm
  · rename_i h
    intro he
    exact h ((Equiv.swap c 0).injective ((hf (Fin.succ_inj.mp he)).trans
      (Equiv.swap_apply_left c 0).symm))

lemma rays_edge [NeZero m] {f : Fin m → Fin m} (hf : Function.Injective f) (c : Fin m)
    {u v : Fin m} (h : (starGraph c).Adj u v) :
    (rays f c u = 0 ∨ rays f c v = 0) ∧
      rays f c u ≠ (f 0).succ ∧ rays f c v ≠ (f 0).succ := by
  refine ⟨?_,rays_clear hf c u,rays_clear hf c v⟩
  rcases (starGraph_adj.mp h).2 with rfl | rfl <;> simp [rays]

lemma tip_edge [NeZero m] {f : Fin m → Fin m} (hf : Function.Injective f)
    {u v : Fin (m+1)} (h : (pathGraph (m+1)).Adj u v) :
    (tip f u = 0 ∧ tip f v = (f 0).succ) ∨ (tip f v = 0 ∧ tip f u = (f 0).succ) ∨
    ∃ a b : Fin m, ((pathGraph m).map f).Adj a b ∧ tip f u = a.succ ∧ tip f v = b.succ := by
  rw [pathGraph_adj] at h
  induction u using Fin.cases <;> induction v using Fin.cases
  · simp at h
  · rename_i v
    have hv : v = 0 := by apply Fin.ext; simp at h ⊢; omega
    exact Or.inl (by simp only [tip,Fin.cases_zero,Fin.cases_succ,hv,and_self])
  · rename_i u
    have hu : u = 0 := by apply Fin.ext; simp at h ⊢; omega
    exact Or.inr (Or.inl (by simp only [tip,Fin.cases_zero,Fin.cases_succ,hu,and_self]))
  · rename_i u v
    have huv : (pathGraph m).Adj u v := by
      rw [pathGraph_adj]
      simp at h
      omega
    refine Or.inr (Or.inr ⟨f u,f v,?_,by simp [tip],by simp [tip]⟩)
    exact (map_adj' _ _ _ _).mpr ⟨hf.ne (ne_of_adj _ huv),u,v,huv,rfl,rfl⟩

theorem lift_path (m : ℕ) (hm : 5 ≤ m) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hstar : ∃ c : Fin m, T m = starGraph c)
    (hpath : Nonempty (T (m+1) ≃g pathGraph (m+1)))
    (hpack : IsPacking m (Set.Icc 2 m) (Function.update T m (pathGraph m))) :
    IsPacking (m+1) (Set.Icc 2 (m+1)) T := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨c,hc⟩ := hstar
  obtain ⟨e⟩ := hpath
  obtain ⟨f,hinj,hd⟩ := hpack
  let top : Set.Icc 2 m := ⟨m,by constructor <;> omega⟩
  let p : Fin m → Fin m := f top
  have hp : Function.Injective p := hinj top
  let g : (i : Set.Icc 2 (m+1)) → Fin i → Fin (m+1) := fun ⟨i,hi⟩ =>
    if h : i = m+1 then fun x => tip p (e (h ▸ x))
    else if h' : i = m then fun x => rays p c (h' ▸ x)
    else fun x => (f ⟨i,⟨hi.1,by have := hi.2; omega⟩⟩ x).succ
  refine ⟨g,?_,?_⟩
  · rintro ⟨i,hi⟩
    by_cases h : i = m+1
    · subst i
      simp only [g,↓reduceDIte]
      exact (tip_inj hp).comp e.injective
    by_cases h' : i = m
    · subst i
      simp only [g,h,↓reduceDIte]
      exact rays_inj hp c
    · simp only [g,dif_neg h,dif_neg h']
      exact (Fin.succ_injective m).comp (hinj ⟨i,⟨hi.1,by have := hi.2; omega⟩⟩)
  · rintro ⟨k,hk⟩ ⟨l,hl⟩ hkl
    have hlt : k < l := hkl
    have hlm := hl.2
    have hkm : k ≠ m+1 := by omega
    rw [Set.disjoint_left]
    intro edge h1 h2
    induction edge using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet,map_adj'] at h1 h2
      obtain ⟨_,u,v,huv,rfl,rfl⟩ := h1
      obtain ⟨_,z,w,hzw,ha,hb⟩ := h2
      by_cases hke : k = m
      · subst k
        have hle : l = m+1 := by omega
        subst l
        simp only [g,dif_pos rfl,dif_neg hkm] at ha hb
        rw [hc] at huv
        obtain ⟨h0,hu,hv⟩ := rays_edge hp c huv
        rcases tip_edge hp (e.map_rel_iff.mpr hzw) with ⟨_,hy⟩ | ⟨_,hy⟩ | ⟨i,j,_,hi,hj⟩
        · exact hv (hb.symm.trans hy)
        · exact hu (ha.symm.trans hy)
        · rcases h0 with h|h
          · exact Fin.succ_ne_zero i (hi.symm.trans (ha.trans h))
          · exact Fin.succ_ne_zero j (hj.symm.trans (hb.trans h))
      let K : Set.Icc 2 m := ⟨k,hk.1,by omega⟩
      change (T k).Adj u v at huv
      have old : s(f K u, f K v) ∈
          ((Function.update T m (pathGraph m) k).map (f K)).edgeSet := by
        rw [Function.update_of_ne hke,mem_edgeSet,map_adj']
        exact ⟨(hinj K).ne ((T k).ne_of_adj huv),u,v,huv,rfl,rfl⟩
      simp only [g,dif_neg hkm,dif_neg hke] at ha hb
      by_cases hle : l = m+1
      · subst l
        simp only [↓reduceDIte] at ha hb
        rcases tip_edge hp (e.map_rel_iff.mpr hzw) with ⟨hz,_⟩ | ⟨hw,_⟩ | ⟨i,j,hij,hi,hj⟩
        · exact Fin.succ_ne_zero _ (ha.symm.trans hz)
        · exact Fin.succ_ne_zero _ (hb.symm.trans hw)
        · have he1 : f K u = i := Fin.succ_inj.mp (ha.symm.trans hi)
          have he2 : f K v = j := Fin.succ_inj.mp (hb.symm.trans hj)
          apply Set.disjoint_left.mp (hd K top (show k < m by omega)) old
          change s(f K u, f K v) ∈
            ((Function.update T m (pathGraph m) m).map p).edgeSet
          rw [Function.update_self,he1,he2,mem_edgeSet]
          exact hij
      by_cases hl' : l = m
      · subst l
        simp only [hle,↓reduceDIte] at ha hb
        rw [hc] at hzw
        rcases (rays_edge hp c hzw).1 with hz | hw
        · exact Fin.succ_ne_zero _ (ha.symm.trans hz)
        · exact Fin.succ_ne_zero _ (hb.symm.trans hw)
      · let L : Set.Icc 2 m := ⟨l,hl.1,by omega⟩
        simp only [dif_neg hle,dif_neg hl'] at ha hb
        have ha' : f L z = f K u := Fin.succ_inj.mp ha
        have hb' : f L w = f K v := Fin.succ_inj.mp hb
        apply Set.disjoint_left.mp (hd K L hlt) old
        change s(f K u, f K v) ∈
          ((Function.update T m (pathGraph m) l).map (f L)).edgeSet
        rw [Function.update_of_ne hl',mem_edgeSet,map_adj']
        exact ⟨(hinj K).ne ((T k).ne_of_adj huv),z,w,hzw,ha',hb'⟩
end Penultimate

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1_H2_R1_H1_R1.H1 :=
  Penultimate.lift_path
