import OMAReductions.R_mo_188826_R1_H2_R1
import Mathlib

/-! A height obstruction for simultaneous high-power residues. -/

namespace FractionObstruction
open Finset

theorem ratio_bound (p n U V : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hu : 0 < U) (hv : 0 < V) (size : 2*U*V < p)
    (A B : Finset ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ U ∧ (a : ZMod p)^(2*n) = 1)
    (hb : ∀ b ∈ B, 0 < b ∧ b ≤ V ∧ (b : ZMod p)^(2*n) = 1) :
    ((A ×ˢ B).filter (fun w => w.1.Coprime w.2)).card ≤ n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R := Polynomial.nthRootsFinset n (1 : ZMod p)
  have hr : R.card ≤ n := by
    exact (@Multiset.toFinset_card_le (ZMod p) (Classical.decEq _) (Polynomial.nthRoots n (1:ZMod p))).trans (Polynomial.card_nthRoots n (1 : ZMod p))
  have small : V < p := by nlinarith
  have nz (b : ℕ) (h : b ∈ B) : (b:ZMod p) ≠ 0 :=
    fun e => (lt_of_le_of_lt (hb b h).2.1 small).not_ge
      (Nat.le_of_dvd (hb b h).1 ((ZMod.natCast_eq_zero_iff b p).mp e))
  apply le_trans _ hr
  apply card_le_card_of_injOn (fun w => ((w.1:ZMod p)/w.2)^2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha',hb'⟩ := mem_product.mp (mem_filter.mp h).1
    apply (Polynomial.mem_nthRootsFinset hn _).mpr
    change (((a:ZMod p)/b)^2) ^ n = 1
    rw [← pow_mul,div_pow,(ha a ha').2.2,(hb b hb').2.2,div_one]
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k he
    obtain ⟨hm,hcop⟩ := mem_filter.mp h
    obtain ⟨km,kcop⟩ := mem_filter.mp k
    obtain ⟨aA,bB⟩ := mem_product.mp hm
    obtain ⟨cA,dB⟩ := mem_product.mp km
    change a.Coprime b at hcop
    change c.Coprime d at kcop
    change ((a:ZMod p)/b)^2 = ((c:ZMod p)/d)^2 at he
    have h₁ : a*d ≤ U*V := Nat.mul_le_mul (ha _ aA).2.1 (hb _ dB).2.1
    have h₂ : c*b ≤ U*V := Nat.mul_le_mul (ha _ cA).2.1 (hb _ bB).2.1
    have h₃ : U*V+U*V < p := by nlinarith
    have eq : a*d = c*b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
      · have hk := (div_eq_div_iff (nz b bB) (nz d dB)).mp he
        rw [← Nat.cast_mul,← Nat.cast_mul] at hk
        exact ((ZMod.natCast_eq_natCast_iff ..).mp hk).eq_of_lt_of_lt (by omega) (by omega)
      · rw [← neg_div] at he
        have hk := (div_eq_div_iff (nz b bB) (nz d dB)).mp he
        have hz : ((a*d+c*b : ℕ) : ZMod p) = 0 := by
          push_cast
          rw [hk,neg_mul,neg_add_cancel]
        have hw := (ZMod.natCast_eq_zero_iff ..).mp hz
        have hh : 0 < a*d := Nat.mul_pos (ha _ aA).1 (hb _ dB).1
        have := Nat.le_of_dvd (by omega : 0 < a*d+c*b) hw
        omega
    have ac : a ∣ c := hcop.dvd_of_dvd_mul_right (by rw [←eq];exact dvd_mul_right ..)
    have ca : c ∣ a := kcop.dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_right ..)
    obtain rfl := Nat.dvd_antisymm ac ca
    exact Prod.ext rfl (Nat.mul_left_cancel (ha _ aA).1 eq.symm)

theorem smooth_pow {n m p a : ℕ} (h : ∀ d : ℕ, d ∣ n ∨ d ∣ m → d ^ n ≡ 1 [MOD p])
    (hh : (4 : ZMod p)^(2*n) = 1) (ha : 0 < a)
    (hs : ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) :
    (a : ZMod p)^(2*n) = 1 := by
  obtain ⟨t,b,rfl,hb⟩ := hs
  have hn : b ≠ 0 := by intro h; simp [h] at ha
  have hp : (b : ZMod p)^n = 1 := by
    have hl : ∀ L : List ℕ, (∀ q ∈ L, q ∣ n ∨ q ∣ m) → (L.prod : ZMod p)^n = 1 := by
      intro L
      induction L with
      | nil => simp
      | cons q L ih =>
        intro hq
        have h₀ : (q : ZMod p)^n = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (h q (hq q (by simp)))
        rw [List.prod_cons,Nat.cast_mul,mul_pow,h₀,ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)),one_mul]
    simpa [Nat.prod_primeFactorsList hn] using hl b.primeFactorsList (fun q hq =>
      hb q ((Nat.mem_primeFactorsList hn).mp hq).1 ((Nat.mem_primeFactorsList hn).mp hq).2)
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow,pow_right_comm, Nat.cast_ofNat,hh,one_pow,one_mul,
    Nat.mul_comm 2 n,pow_mul,hp,one_pow]

theorem four {p n : ℕ} (hp : p = 2*n*(n+1)+1)
    (ht : (2 : ZMod p)^n = (-1)^(n/2+1)*(2*n+1)) :
    (4 : ZMod p)^(2*n) = 1 := by
  have h : 2*(n:ZMod p)*(n+1)+1 = 0 := by
    exact_mod_cast (show ((2*n*(n+1)+1:ℕ):ZMod p) = 0 by rw [←hp];exact ZMod.natCast_self p)
  have he : (2*(n:ZMod p)+1)^2 = -1 := by linear_combination 2*h
  rw [show (4:ZMod p) = 2^2 by norm_num,← pow_mul,show 2*(2*n) = n*4 by ring,
    pow_mul,ht,mul_pow,pow_right_comm (-1:ZMod p), show (-1:ZMod p)^4 = 1 by norm_num,
    one_pow,one_mul,show (2*(n:ZMod p)+1)^4 = ((2*n+1)^2)^2 by ring,he]
  norm_num

theorem sparse (p n m : ℕ) (hp : p.Prime) (hn : 0 < n) (form : p = 2*n*(n+1)+1)
    (ht : (2 : ZMod p)^n = (-1)^(n/2+1)*(2*n+1))
    (h : ∀ d : ℕ, d ∣ n ∨ d ∣ m → d ^ n ≡ 1 [MOD p]) :
    ∀ (U V : ℕ), 0 < U → 0 < V → 2*U*V < p →
    ∀ A B : Finset ℕ,
    (∀ a ∈ A, 0 < a ∧ a ≤ U ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    (∀ a ∈ B, 0 < a ∧ a ≤ V ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    ((A ×ˢ B).filter (fun w => w.1.Coprime w.2)).card ≤ n := by
  intro U V hu hv size A B ha hb
  apply ratio_bound p n U V hp hn hu hv size A B
  · intro a hA
    obtain ⟨hl,hh,hs⟩ := ha a hA
    exact ⟨hl,hh,smooth_pow h (four form ht) hl hs⟩
  · intro a hA
    obtain ⟨hl,hh,hs⟩ := hb a hA
    exact ⟨hl,hh,smooth_pow h (four form ht) hl hs⟩

end FractionObstruction

theorem OMA.solution : OMA.R_mo_188826_R1_H2_R1.H2 := FractionObstruction.sparse
