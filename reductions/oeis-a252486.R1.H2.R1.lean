import OMAReductions.R_oeis_a252486_R1
import Mathlib

/-!
Enlarge the effective sixth-power interval and leave a four-class
Waring estimate. This avoids any assumption about the threshold in an
asymptotic Waring theorem. The threshold in H2 is part of the open step.
-/
namespace OMA.R_oeis_a252486_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 704 ≤ x → x ≤ 10^6207 →
    ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = x

def H2 : Prop :=
  ∀ x : ℕ, 10^6207 < x → x%504 ∈ ([1,217,225,441] : List ℕ) →
    ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ 63 ∧ (l.map (· ^ 6)).sum = x

set_option maxRecDepth 8192 in
private theorem residues (k : ℕ) (h : (k+1).Prime) (hk : 7 < k+1) :
    ((k+1)^6-k^6)%504 ∈ ([1,217,225,441] : List ℕ) := by
  have hc : (k+1).Coprime 504 := h.coprime_iff_not_dvd.mpr (by
    intro hd
    have e : 504 = 2^3*(3^2*7) := by decide
    rw [e] at hd
    rcases h.dvd_mul.mp hd with h2|h37
    · have := Nat.le_of_dvd (by decide : 0 < 2) (h.dvd_of_dvd_pow h2)
      omega
    rcases h.dvd_mul.mp h37 with h3|h7
    · have := Nat.le_of_dvd (by decide : 0 < 3) (h.dvd_of_dvd_pow h3)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) h7
      omega)
  have check : ∀ i : Fin 504, ((i:ℕ)+1).Coprime 504 →
      (((i:ℕ)+1)^6-(i:ℕ)^6)%504 ∈ ([1,217,225,441] : List ℕ) := by decide +kernel
  have hm : k%504 ≡ k [MOD 504] := Nat.mod_mod _ _
  have h1 := hm.add_right 1
  have he : (k%504+1).Coprime 504 := by
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm,Nat.gcd_rec] at hc ⊢
    change (k%504+1)%504 = (k+1)%504 at h1
    rwa [h1]
  have hd : (k%504+1)^6-(k%504)^6 ≡ (k+1)^6-k^6 [MOD 504] := by
    apply Nat.ModEq.add_right_cancel (hm.pow 6)
    rw [Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _),
      Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)]
    exact h1.pow 6
  rw [← show ((k%504+1)^6-(k%504)^6)%504 = ((k+1)^6-k^6)%504 from hd]
  exact check ⟨k%504,Nat.mod_lt _ (by decide)⟩ he

theorem main : H1 → H2 → OMA.R_oeis_a252486_R1.H2 := by
  intro small tail p hp hlo
  have h : 20 < p := lt_trans (by decide : 20 < 10^200) hlo
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Nat.succ_sub_one]
  have low : 704 ≤ (k+1)^6-k^6 := by
    have h5 := Nat.pow_le_pow_left (by omega : 20 ≤ k) 5
    have h6 := Nat.mul_le_mul_right (k+1) (Nat.pow_le_pow_left (by omega : k ≤ k+1) 5)
    apply Nat.le_sub_of_add_le
    linarith
  rcases le_or_gt ((k+1)^6-k^6) (10^6207) with hle|hgt
  · exact small _ low hle
  · exact tail _ hgt (residues k hp (by omega))

end OMA.R_oeis_a252486_R1_H2_R1

