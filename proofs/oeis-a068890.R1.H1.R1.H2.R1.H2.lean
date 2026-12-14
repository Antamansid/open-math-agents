import OMAReductions.R_oeis_a068890_R1_H1_R1_H2_R1
import Mathlib

namespace UniversalTail

theorem fifthRoot {k t : ℕ} (hk : 2 ≤ k) (ht : t % 25 = 7) :
    ∃ r : ℕ, r ^ 5 ≡ t [MOD 5 ^ k] := by
  have : IsCyclic (ZMod (5 ^ k))ˣ :=
    ZMod.isCyclic_units_of_prime_pow 5 (by decide) (by decide) k
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod (5 ^ k))ˣ)
  let c := (g.val).val
  have gen (x : ℕ) (hx : x.Coprime 5) : ∃ a : ℕ, c ^ a ≡ x [MOD 5 ^ k] := by
    obtain ⟨a, ha⟩ := hg (ZMod.unitOfCoprime x (hx.pow_right k))
    refine ⟨a, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
    have hc : (c : ZMod (5 ^ k)) = g.val := by simp [c]
    dsimp only at ha
    rw [Nat.cast_pow, hc, ← Units.val_pow_eq_pow_val, ha, ZMod.coe_unitOfCoprime]
  have h5 : t.Coprime 5 := ((Nat.prime_five.coprime_iff_not_dvd).mpr (by omega)).symm
  obtain ⟨a, ha⟩ := gen t h5
  obtain ⟨e, he⟩ := gen 2 (by decide)
  have heq : 2 ^ a ≡ t ^ e [MOD 25] := by
    apply Nat.ModEq.of_dvd (show 25 ∣ 5 ^ k from pow_dvd_pow 5 hk)
    refine (he.symm.pow a).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact ha.pow e
  have hz : 16 ^ a ≡ 1 [MOD 25] := by
    change (2 ^ 4) ^ a ≡ 1 [MOD 25]
    rw [← pow_mul, mul_comm, pow_mul]
    refine (heq.pow 4).trans ?_
    rw [← pow_mul, mul_comm, pow_mul]
    have ht4 : t ^ 4 ≡ 1 [MOD 25] := ((show t ≡ 7 [MOD 25] from ht).pow 4).trans (by decide)
    simpa using ht4.pow e
  have hr : 16 ^ (a % 5) ≡ 1 [MOD 25] := by
    have h := (show 16 ^ 5 ≡ 1 [MOD 25] by decide).pow (a / 5)
    have h' := (Nat.ModEq.refl (16 ^ (a % 5))).mul h
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h'
    exact h'.symm.trans hz
  have h0 : a % 5 = 0 := by
    have hi := Nat.mod_lt a (by decide : 0 < 5)
    generalize a % 5 = i at hr hi ⊢
    have : ∀ i : Fin 5, 16 ^ i.val ≡ 1 [MOD 25] → i.val = 0 := by decide
    exact this ⟨i, by omega⟩ hr
  refine ⟨c ^ (a / 5), ?_⟩
  rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)]
  exact ha

theorem oddRoot {k t n : ℕ} (hk : 2 ≤ k) (ht : t % 25 = 7)
    (ho : Odd n) (hn : ¬ 25 ∣ n) : ∃ r : ℕ, r ^ n ≡ t [MOD 5 ^ k] := by
  obtain ⟨l, hl, h5, hd⟩ : ∃ l : ℕ, Odd l ∧ ¬ 5 ∣ l ∧ n ∣ 5 * l := by
    by_cases h : 5 ∣ n
    · obtain ⟨l,rfl⟩ := h
      exact ⟨l, by rw [Nat.odd_iff] at ho ⊢; omega, by omega, dvd_refl _⟩
    exact ⟨n,ho,h,dvd_mul_left _ _⟩
  have ht5 : t.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm
  have hφ : Nat.totient (5 ^ k) = 5 ^ (k-1) * 4 := Nat.totient_prime_pow Nat.prime_five (by omega)
  have hc : l.Coprime (Nat.totient (5 ^ k)) := by
    rw [hφ]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right _).mul_right
      ((Nat.coprime_two_right.mpr hl).pow_right 2)
  have hp : 1 < Nat.totient (5 ^ k) := by
    rw [hφ]
    have : 0 < 5 ^ (k-1) := by positivity
    omega
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp
  obtain ⟨r, hr⟩ := fifthRoot hk ht
  obtain ⟨d, hd⟩ := hd
  refine ⟨r ^ (d * u), ?_⟩
  rw [← pow_mul, show d*u*n = 5*(l*u) by rw [← mul_assoc,hd]; ring, pow_mul]
  refine (hr.pow _).trans ?_
  have h := (Nat.ModEq.pow_totient (ht5.pow_right k)).pow (l*u / Nat.totient (5^k))
  rw [← pow_mul, one_pow] at h
  have hy := (Nat.ModEq.refl t).mul h
  rw [mul_one, ← pow_succ', show Nat.totient (5^k) * (l*u / Nat.totient (5^k)) + 1 = l*u by
    rw [add_comm, ← hu, Nat.mod_add_div]] at hy
  exact hy

theorem keep_digit {x y k j : ℕ} (h : x ≡ y [MOD 10 ^ k]) (hj : j < k) :
    x / 10 ^ j % 2 = y / 10 ^ j % 2 := by
  have hd : 10 ^ j * 2 ∣ 10 ^ k :=
    dvd_trans (mul_dvd_mul_left _ (show 2 ∣ 10 by decide))
      (by rw [← pow_succ]; exact pow_dvd_pow _ hj)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, (h.of_dvd hd : x % _ = y % _)]

theorem suffix_table (k : ℕ) (hk : 2 ≤ k) :
    ∃ q : ℕ, q < 5 ^ k ∧ (2 ^ k * q) % 25 = 7 ∧ q % 2 = k % 2 ∧
    ∀ j < k, 2 ^ k * q / 10 ^ j % 2 = j % 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨8, by decide, by decide, by decide, ?_⟩
    intro j hj
    interval_cases j <;> decide
  | succ k hk ih =>
    obtain ⟨q, hsize, ht, hq, hj⟩ := ih
    let d := 4 + 2 * ((k + 1) % 2) - q % 4
    have hd : d % 2 = k % 2 := by unfold d; omega
    let s := q + 5 ^ k * d
    have hmod : s % 4 = 2 * ((k+1)%2) := by
      have hf : 5 ^ k ≡ 1 [MOD 4] := by
        simpa using (show 5 ≡ 1 [MOD 4] by decide).pow k
      have he : s % 4 = (q+d)%4 := by
        change s ≡ q+d [MOD 4]
        simpa [s] using (hf.mul_right d).add_left q
      rw [he]
      unfold d
      omega
    have he : 2 ^ (k+1) * (s / 2) = 2 ^ k * q + 10 ^ k * d := by
      rw [pow_succ, mul_assoc, show 2 * (s/2) = s by omega]
      unfold s
      rw [mul_add, ← mul_assoc, ← mul_pow, show (2:ℕ)*5 = 10 by decide]
    have hsize' : s / 2 < 5 ^ (k+1) := by
      have hle := Nat.mul_le_mul_left (5 ^ k) (show d ≤ 6 by unfold d; omega)
      unfold s
      rw [pow_succ]
      omega
    refine ⟨s / 2, hsize', ?_, by omega, ?_⟩
    · rw [he]
      have h25 : 25 ∣ 10 ^ k := dvd_trans (show 25 ∣ 10 ^ 2 by decide) (pow_dvd_pow _ hk)
      exact ((Nat.ModEq.refl _).add ((Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left h25 d)))).trans (by simpa using (show 2^k*q ≡ 7 [MOD 25] from ht))
    intro j h
    rw [he]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact (keep_digit (show 2^k*q+10^k*d ≡ 2^k*q [MOD 10^k] from
        Nat.add_mul_mod_self_left ..) hlt).trans (hj j hlt)
    · rw [Nat.add_mul_div_left _ _ (by positivity)]
      have hsmall : 2 ^ j * q / 10 ^ j % 2 = 0 := by
        have hsz := Nat.mul_lt_mul_of_pos_left hsize (show 0 < 2 ^ j by positivity)
        rw [← mul_pow, show (2:ℕ)*5 = 10 by decide] at hsz
        rw [Nat.div_eq_of_lt hsz]
      omega

theorem universal_tail (k : ℕ) (hk : 2 ≤ k) :
    ∃ t : ℕ, t < 10 ^ k ∧ t % 25 = 7 ∧
      (∀ j < k, t / 10 ^ j % 2 = j % 2) ∧
      ∀ n : ℕ, Odd n → ¬ 25 ∣ n → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ Even m ∧ ¬ 10 ∣ m ∧
        m ^ n ≡ t [MOD 10 ^ k] := by
  obtain ⟨q,hq,ht,_,hpar⟩ := suffix_table k hk
  let t := 2 ^ k * q
  have hs : t < 10 ^ k := by
    simpa only [← mul_pow, show (2:ℕ)*5 = 10 by decide] using
      Nat.mul_lt_mul_of_pos_left hq (show 0 < 2 ^ k by positivity)
  refine ⟨t, hs, ht, hpar, ?_⟩
  intro n ho hn B
  obtain ⟨r, hr⟩ := oddRoot hk ht ho hn
  have hc : Nat.Coprime (2^k) (5^k) :=
    ((show Nat.Coprime 2 5 by decide).pow_left k).pow_right k
  obtain ⟨w, hw, hw'⟩ := Nat.chineseRemainder hc 0 r
  let m := w + 10 ^ k * B
  have he : m ≡ w [MOD 2^k * 5^k] := by
    rw [← mul_pow, show (2:ℕ)*5 = 10 by decide]
    exact Nat.add_mul_mod_self_left ..
  obtain ⟨h2,h5⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr he
  have hm := Nat.modEq_zero_iff_dvd.mp (h2.trans hw)
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero (fun e => hn (e.symm ▸ dvd_zero _))
  have hres : m^n ≡ t [MOD 10^k] := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow]
    refine (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_, ((h5.trans hw').pow n).trans hr⟩
    exact (Nat.modEq_zero_iff_dvd.mpr (hm.trans (dvd_pow_self m (by omega)))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ q)).symm
  refine ⟨m, ?_, even_iff_two_dvd.mpr ((dvd_pow_self 2 (show k ≠ 0 by omega)).trans hm), ?_, hres⟩
  · have hpos : 1 ≤ 10 ^ k := Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right B hpos
    unfold m
    omega
  · intro hm10
    have hd : 5 ∣ 10 ^ k := (show 5 ∣ 10 by decide).trans (dvd_pow_self _ (by omega))
    have hz : 5 ∣ m ^ n := (show 5 ∣ 10 by decide).trans (hm10.trans (dvd_pow_self _ (by omega)))
    have hh : 5 ∣ 2^k*q := Nat.modEq_zero_iff_dvd.mp
      ((hres.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hz))
    omega

theorem four_digits (n : ℕ) (ho : Odd n) :
    (∃ m : ℕ, Even m ∧ ∀ j < 4, m ^ n / 10 ^ j % 2 = j % 2) ↔ ¬ 25 ∣ n := by
  constructor
  · rintro ⟨m, hm, hall⟩ ⟨d,rfl⟩
    have ha := hall 0 (by decide)
    have hb := hall 1 (by decide)
    have hc := hall 2 (by decide)
    have hd := hall 3 (by decide)
    norm_num only [pow_zero, pow_one, Nat.reducePow, Nat.reduceMod, Nat.div_one] at ha hb hc hd
    have hv : 0 < d := by
      by_contra! h
      rw [show d = 0 by omega] at ho
      simp at ho
    have h16 : 16 ∣ m ^ (25*d) :=
      dvd_trans (show 16 ∣ m ^ 4 from pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hm) 4)
        (pow_dvd_pow _ (by omega))
    have hres : ∀ i : Fin 125, i.val ^ 25 % 125 = 0 ∨ i.val ^ 25 % 125 = 1 ∨
        i.val ^ 25 % 125 = 57 ∨ i.val ^ 25 % 125 = 68 ∨ i.val ^ 25 % 125 = 124 := by
      decide +kernel
    have hx := hres ⟨m ^ d % 125, Nat.mod_lt _ (by decide)⟩
    dsimp only at hx
    rw [← Nat.pow_mod, ← pow_mul, mul_comm d 25] at hx
    omega
  · intro hn
    obtain ⟨t,_,_,hp,h⟩ := universal_tail 4 (by decide)
    obtain ⟨m,_,he,_,hm⟩ := h n ho hn 2
    exact ⟨m, he, fun j hj => (keep_digit hm hj).trans (hp j hj)⟩

end UniversalTail

theorem OMA.solution : OMA.R_oeis_a068890_R1_H1_R1_H2_R1.H2 := UniversalTail.four_digits
