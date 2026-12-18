import OMAReductions.R_OeisA110835_conjecture_R3
import Mathlib
/-! An integer square-root construction for prime transfer.
Inspired by Yi Yu, Zenodo 24703637, Theorem 1. In contrast with plain
containment the left endpoint may undershoot by one. Choose the minimal
sum q with q² ≥ 4x and round sqrt(q²+4-4x) down in that parity.
This also handles exact squares x without increasing q. -/

namespace PrimeFringe

set_option maxHeartbeats 600000 in
lemma balanced (x : ℕ) (hx : 8 ≤ x) :
    ∃ a b : ℕ, 2 ≤ b ∧ b < a ∧ (a+b-1)^2 < 4*x ∧
       x ≤ a*b+1 ∧ a*b+b < x+a ∧ (a-b)^2 ≤ 2*(a+b)+2 := by
  let q := (4*x-1).sqrt+1
  have upl : 4*x ≤ q^2 := by
    have h : 4*x-1 < q^2 := Nat.lt_succ_sqrt' (4*x-1)
    omega
  have low : (q-1)^2 < 4*x := by
    dsimp [q]
    have := Nat.sqrt_le' (4*x-1)
    omega
  have qmin : 6 ≤ q := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : q ≤ 5) 2
    omega
  have qlo : q^2+2 ≤ 4*x+2*q := by
    have h : q-1+1=q := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) h]
  let z := q^2+4-4*x
  have zz : z+4*x = q^2+4 := Nat.sub_add_cancel (by omega)
  have zlo : 4 ≤ z := by omega
  have zhi : z ≤ 2*q+2 := by omega
  let u := z.sqrt
  have hu : u^2 ≤ z := Nat.sqrt_le' _
  have hu' : z < (u+1)^2 := Nat.lt_succ_sqrt' _
  have umin : 2 ≤ u := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : u+1 ≤ 2) 2
    omega
  let r := u-(u+q)%2
  have rp : r%2=q%2 := by dsimp [r]; omega
  have hrl : r^2 ≤ z := (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans hu
  have hrh : z < (r+2)^2 :=
    hu'.trans_le (Nat.pow_le_pow_left (by dsimp [r]; omega) _)
  have rh : r+4 ≤ q := by
    by_contra! h
    have h' : q ≤ r+2 := by omega
    have hsq := Nat.pow_le_pow_left (show q-2 ≤ r by omega) 2
    have e : q-2+2=q := by omega
    linarith only [hsq,e,congrArg (fun z : ℕ => z^2) e,hrl,zhi,Nat.mul_le_mul_right q qmin]
  let b := (q-r)/2
  let a := b+r
  have eq : a+b=q := by dsimp [a,b]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hba : b<a := by dsimp [a]; omega
  have hb : 2 ≤ b := by dsimp [b]; omega
  have ha : a-b=r := by dsimp [a]; omega
  have identity : q^2=4*(a*b)+r^2 := by rw [← eq]; dsimp [a];ring
  refine ⟨a,b,hb,hba,by rwa [eq],by omega,?_,by rw [ha,eq];omega⟩
  linarith only [hrh, zz, identity, show a=b+r from rfl]

end PrimeFringe

set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_OeisA110835_conjecture_R3.H1 := by
  intro n m hn hm hlt far
  have hx : 8 ≤ n*m := hn.trans (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨a,b,hb,hba,lo,lower,upper,small⟩ := PrimeFringe.balanced (n*m) hx
  have nd : n-m+m=n := by omega
  have use : 4*(n*m)+16*(n+m) ≤ (n+m)^2+64 := by
    have e (u v : ℕ) : (u+8)^2 + 4*((u+v)*v) + 16*(u+v+v) =
        (u+v+v)^2 + 64 + 32*(u+v) := by ring
    have := e (n-m) m
    rw [nd] at this
    omega
  have sep : a+b+8 ≤ n+m := by
    by_contra! h
    have d : n+m-8 ≤ a+b-1 := by omega
    have ht : n+m-8+8=n+m := by omega
    have hh := Nat.pow_le_pow_left d 2
    linarith only [use, lo, hh, congrArg (fun z : ℕ => z^2) ht,ht]
  have wide : 3*(a-b)<n-m := by
    have key (u v : ℕ) : (u+v+v)^2 = u^2+4*((u+v)*v) := by ring
    have en := key (n-m) m
    have ea := key (a-b) b
    rw [nd] at en
    rw [show a-b+b = a by omega] at ea
    have sh := Nat.pow_le_pow_left sep 2
    have sq : (3*(a-b))^2 < (n-m)^2 := by
      linarith only [sh,en,ea,small,lower]
    by_contra! h
    exact sq.not_ge (Nat.pow_le_pow_left h 2)
  refine ⟨a,b,hb,hba,by omega,lower,?_⟩
  rw [mul_add,mul_one,mul_add n,mul_one]
  omega
