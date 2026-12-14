import OMAReductions.R_oeis_a262730_R1
import Mathlib

/-!
Select two cube arguments by monotone inversion, allowing the first
argument to move back through a window of exponential length in s.
On each dyadic scale all selected deficits are smaller than the fixed
modulus 2^(6s). A single modular hit suffices. Existence of those hits
on arbitrarily large scales remains open.
-/
namespace OMA.R_oeis_a262730_R1_H1_R2

/-- Uniform estimate for every integer p in the block. -/
def H1 : Prop :=
  ∀ s p : ℕ, 512 ≤ s → (2^s)^6 ≤ p → p < 64*(2^s)^6 →
    let J := 2^s/(512*s^3)
    let u := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2) (s*(2^s)^4)
    1 ≤ J ∧ ∀ j < J,
      let x := u-j
      let y := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2-(x^3).primeCounting) (2^(3*s-1))
      let a := (x^3).primeCounting + (y^3).primeCounting
      0 < x ∧ 0 < y ∧ a ≤ p^2 ∧ p^2 < a + (2^s)^6

/-- A short residue search with one common modulus for the entire block. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ s > B, ∃ p : ℕ, p.Prime ∧ (2^s)^6 ≤ p ∧ p < 64*(2^s)^6 ∧
    ∃ j < 2^s/(512*s^3),
      let u := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2) (s*(2^s)^4)
      let x := u-j
      let y := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2-(x^3).primeCounting) (2^(3*s-1))
      (x^3).primeCounting + (y^3).primeCounting ≡ p^2 [MOD (2^s)^6]

theorem main : H1 → H2 → OMA.R_oeis_a262730_R1.H1 := by
  intro hwin hmod
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨s,hs,p,hp,hlo,hhi,j,hj,hc⟩ := hmod (B+512)
  have h := (hwin s p (by omega) hlo hhi).2 j hj
  let u := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2) (s*(2^s)^4)
  let x := u-j
  let y := Nat.findGreatest (fun i => (i^3).primeCounting ≤ p^2-(x^3).primeCounting) (2^(3*s-1))
  let a := (x^3).primeCounting + (y^3).primeCounting
  obtain ⟨hx,hy,hu,hv⟩ : 0 < x ∧ 0 < y ∧ a ≤ p^2 ∧ p^2 < a+(2^s)^6 := h
  have hd : (2^s)^6 ∣ p^2 - a := (Nat.modEq_iff_dvd' hu).mp hc
  have eq : p^2 = a := by
    by_contra he
    have := Nat.le_of_dvd (by omega : 0 < p^2-a) hd
    omega
  have hb : B < p := (show B < s by omega).trans
    (Nat.lt_two_pow_self.trans_le ((Nat.le_self_pow (by decide : 6 ≠ 0) _).trans hlo))
  exact ⟨p,⟨hp,x,y,hx,hy,eq⟩,hb⟩

end OMA.R_oeis_a262730_R1_H1_R2
