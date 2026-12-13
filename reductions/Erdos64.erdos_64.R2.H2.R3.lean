import OMAReductions.R_Erdos64_erdos_64_R2
import Mathlib

/-! A density interpolation for the triangle case of Erdős–Gyárfás.
L consists of the cubic vertices. E totals the excess degrees above four.
B counts cubic vertices on triangles with a degree-four apex. I counts
those whose cubic edge on that triangle is an isolated pair in G[L].
Components of G[L] of sizes two and three witness the deficits in H1.
This permits three different searches. With no isolated pair on such a
triangle the cubic fraction is at least 12/17. With no such triangle at
all it is at least 8/11, even though other triangles are allowed. -/
namespace OMA.R_Erdos64_erdos_64_R2_H2_R3
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  let L := univ.filter (fun x => G.degree x = 3)
  let E := ∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), (G.degree x - 4)
  let B := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)).card
  let I := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
    (∀ z, G.Adj a z → G.degree z = 3 → z = b) ∧
    (∀ z, G.Adj b z → G.degree z = 3 → z = a))).card
  I ≤ B ∧ B ≤ L.card ∧
    12*n + 3*E ≤ 17*L.card + I ∧
    16*n + 4*E ≤ 22*L.card + B + I

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  let L := univ.filter (fun x => G.degree x = 3)
  let E := ∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), (G.degree x - 4)
  let B := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)).card
  let I := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
    (∀ z, G.Adj a z → G.degree z = 3 → z = b) ∧
    (∀ z, G.Adj b z → G.degree z = 3 → z = a))).card
  0 < I → (I ≤ B ∧ B ≤ L.card ∧
    12*n + 3*E ≤ 17*L.card + I ∧
    16*n + 4*E ≤ 22*L.card + B + I) →
  ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  let L := univ.filter (fun x => G.degree x = 3)
  let E := ∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), (G.degree x - 4)
  let B := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)).card
  let I := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
    (∀ z, G.Adj a z → G.degree z = 3 → z = b) ∧
    (∀ z, G.Adj b z → G.degree z = 3 → z = a))).card
  I = 0 → 0 < B → 12*n + 3*E ≤ 17*L.card →
  16*n + 4*E ≤ 22*L.card + B →
  ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

def H4 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  let L := univ.filter (fun x => G.degree x = 3)
  let E := ∑ x ∈ univ.filter (fun x => G.degree x ≠ 3), (G.degree x - 4)
  let B := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)).card
  let I := (L.filter (fun a => ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧
    G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
    (∀ z, G.Adj a z → G.degree z = 3 → z = b) ∧
    (∀ z, G.Adj b z → G.degree z = 3 → z = a))).card
  I = 0 → B = 0 → 8*n + 2*E ≤ 11*L.card →
  ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2.H2 := by
  intro budget paired marked other n G dec low edge nbr pair cut tri ring density
  have bound := budget n G low edge nbr pair cut
  have p := paired n G low edge nbr pair cut tri ring density
  have m := marked n G low edge nbr pair cut tri ring density
  have o := other n G low edge nbr pair cut tri ring density
  dsimp only at bound p m o
  have split {B I : ℕ} (_ : I ≤ B) : 0 < I ∨ I = 0 ∧ 0 < B ∨ I = 0 ∧ B = 0 := by omega
  rcases split bound.1 with hp|⟨hi,hb⟩|⟨hi,hb⟩
  · exact p hp bound
  · exact m hi hb (by omega) (by omega)
  · exact o hi hb (by omega)

end OMA.R_Erdos64_erdos_64_R2_H2_R3

