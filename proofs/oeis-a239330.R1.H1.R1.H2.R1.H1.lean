import OMAReductions.R_oeis_a239330_R1_H1_R1_H2_R1

/-!
Prime positions are marked at multiples of 18 in one natural number. Taking a low
prefix modulo 2^18-1 counts its markers because 2^18 is congruent to one and
the number of positions is smaller than the modulus. Each 14-bit field of word
contains two 7-bit indices. Only checked pairs with the required primalities
and bounds are used. The idea of using binary marks to exclude proper multiples
also occurs in the A352305 small sieve in the project Wiki.
-/
namespace PrimeGrid

def geom (d k : ℕ) : ℕ := ((1 <<< (d*k))-1) / ((1 <<< d)-1)

theorem step (d k : ℕ) (hd : 0 < d) :
    geom d (k+1) = (geom d k <<< d) + 1 := by
  have E (l : ℕ) : geom d l * (2^d-1) = 2^(d*l)-1 := by
    have H : 2^d - 1 ∣ 2^(d*l) - 1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    simp only [geom,Nat.shiftLeft_eq,one_mul]
    exact Nat.div_mul_cancel H
  have pos : 0 < 2^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [E, Nat.shiftLeft_eq,add_mul,one_mul,mul_right_comm, E,Nat.mul_succ,pow_add]
  have h : 0 < 2^(d*k) := by positivity
  rw [Nat.sub_mul,one_mul]
  have ht := Nat.le_mul_of_pos_left (2^d) h
  omega

theorem bit (d k i : ℕ) (hd : 0 < d) :
    (geom d k).testBit i = true ↔ d ∣ i ∧ i < d*k := by
  induction k generalizing i with
  | zero => simp [geom]
  | succ k ih =>
    rw [step _ _ hd,Nat.mul_succ]
    have div : 2 ∣ geom d k <<< d := by
      rw [Nat.shiftLeft_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
      simp;omega
    | succ i =>
      have he : ((geom d k <<< d)+1)/2 = (geom d k <<< d)/2 := by omega
      rw [Nat.testBit_add_one,he,← Nat.testBit_add_one,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ih]
      by_cases h : d ≤ i+1
      · rw [Nat.dvd_sub_iff_left h (dvd_refl _)]
        omega
      have nd := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (lt_of_not_ge h)
      simp [nd];omega

def multiples (d : ℕ) := geom (18*d) (32768/d+1) <<< (36*d)
def strike : ℕ → ℕ
  | 0 => geom 18 2
  | k+1 => if (k+2).Prime then strike k ||| multiples (k+2) else strike k

def grid := geom 18 32769 ^^^ (geom 18 32769 &&& strike 181)

theorem multiple (d i : ℕ) (hd : 0 < d) (hi : i ≤ 32768) :
    (multiples d).testBit (18*i) = true ↔ d ∣ i ∧ 2*d ≤ i := by
  rw [multiples,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit _ _ _ (by omega)]
  have hb : 32768 < (32768/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  rw [mul_comm _ d] at hb
  rw [mul_assoc]
  by_cases le : 2*d ≤ i
  · have eq : 18*i-36*d = 18*(i-2*d) := by omega
    rw [eq, Nat.mul_dvd_mul_iff_left (by decide : 0 < 18),
        Nat.dvd_sub_iff_left le (dvd_mul_left d 2)]
    omega
  omega

theorem struck (k i : ℕ) (hi : i ≤ 32768) :
    (strike k).testBit (18*i) = true ↔
      i < 2 ∨ ∃ d : ℕ, d.Prime ∧ d ≤ k+1 ∧ d ∣ i ∧ 2*d ≤ i := by
  induction k with
  | zero =>
    rw [strike, bit _ _ _ (by decide)]
    simp only [dvd_mul_right,true_and]
    have no : ¬∃ d : ℕ, d.Prime ∧ d ≤ 0+1 ∧ d ∣ i ∧ 2*d ≤ i := by
      rintro ⟨d,a,b,_⟩; have := a.two_le; omega
    rw [or_iff_left no];omega
  | succ k ih =>
    by_cases prime : (k+2).Prime
    swap
    · rw [strike,if_neg prime,ih]
      constructor
      · rintro (h|⟨d,a,b,c,e⟩)
        · exact .inl h
        exact .inr ⟨d,a,by omega,c,e⟩
      rintro (h|⟨d,a,b,c,e⟩)
      · exact .inl h
      have ne : d ≠ k+2 := by intro h; rw [h] at a; contradiction
      exact .inr ⟨d,a,by omega,c,e⟩
    rw [strike,if_pos prime,Nat.testBit_or,Bool.or_eq_true,ih,multiple _ _ (by omega) hi]
    constructor
    · rintro ((h|⟨d,a,b,c,e⟩)|⟨c,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d,a,by omega,c,e⟩
      exact Or.inr ⟨k+2,prime,le_rfl,c,e⟩
    rintro (h|⟨d,a,b,c,e⟩)
    · exact Or.inl (Or.inl h)
    by_cases h : d=k+2
    · subst d; exact Or.inr ⟨c,e⟩
    exact Or.inl (Or.inr ⟨d,a,by omega,c,e⟩)

theorem hit (i : ℕ) (hi : i ≤ 32768) : grid.testBit (18*i) = true ↔ i.Prime := by
  have H := (bit 18 32769 (18*i) (by decide)).mpr ⟨dvd_mul_right _ _,by omega⟩
  rw [grid,Nat.testBit_xor,Nat.testBit_and,H]
  simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, struck _ _ hi]
  constructor
  · intro hn
    have hi2 : 2 ≤ i := by by_contra! h; exact hn (.inl h)
    by_contra h
    let d := i.minFac
    have D : 2 ≤ d := (Nat.minFac_prime (by omega : i≠1)).two_le
    have sq : d^2 ≤ i := Nat.minFac_sq_le_self (by omega) h
    have le : d ≤ 181+1 := by
      by_contra! H
      have := Nat.pow_le_pow_left (show 183 ≤ d by omega) 2
      omega
    exact hn (.inr ⟨d,Nat.minFac_prime (by omega),le,Nat.minFac_dvd i,by nlinarith⟩)
  · intro hp
    rintro (h|⟨d,a,_,c,e⟩)
    · exact (not_lt_of_ge hp.two_le) h
    have := a.two_le
    have := (Nat.dvd_prime hp).mp c
    omega

theorem digit (i : ℕ) (hi : i ≤ 32768) :
    grid / 2^(18*i) % 2^18 = if i.Prime then 1 else 0 := by
  rw [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j=0
  · subst j
    rw [add_zero]
    by_cases h : i.Prime
    · simp [h,(hit i hi).mpr h]
    have hn : grid.testBit (18*i) = false := Bool.eq_false_iff.mpr (mt (hit i hi).mp h)
    simp [h,hn]
  have z : (if i.Prime then (1:ℕ) else 0).testBit j = false := by
    split
    · rw [← pow_zero (2:ℕ),Nat.testBit_two_pow];simp [Ne.symm hj]
    simp
  rw [z]
  by_cases h : j < 18
  · have H : (geom 18 32769).testBit (18*i+j) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨d,_⟩ := (bit 18 32769 _ (by decide)).mp hh
      omega
    rw [grid,Nat.testBit_xor,Nat.testBit_and,H]
    simp
  simp [h]

theorem partialSum (k : ℕ) (hk : k ≤ 32769) :
    (grid % 2^(18*k)) % 262143 = Nat.count Nat.Prime k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have pow : 2^(18*k) % 262143 = 1 := by
      have h : 2^18 ≡ 1 [MOD 262143] := by decide
      rw [pow_mul]
      have h' := h.pow k
      rw [one_pow] at h'
      exact h'
    rw [Nat.mul_succ,pow_add,Nat.mod_mul,digit k (by omega),Nat.add_mod,
      ih (by omega), Nat.mul_mod,pow,one_mul,Nat.mod_mod,Nat.count_succ]
    have le := Nat.count_le Nat.Prime (n:=k)
    split <;> omega

def pc (n : ℕ) := (grid &&& ((1 <<< (18*(n+1)))-1)) % 262143

theorem correct (n : ℕ) (hn : n ≤ 32768) : pc n = Nat.primeCounting n := by
  rw [pc,Nat.shiftLeft_eq,one_mul]
  have mask (k : ℕ) : grid &&& (2^k-1) = grid % 2^k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Bool.and_comm]
  rw [mask]
  exact partialSum (n+1) (by omega)
def word : ℕ := 0x62048b040c0821c500820208082022c7920450105022010502082a128740851024186129c935021859202185a40c5c3090a184920248083064818b109030f065c9142450f38020c09a040c40f040c10504201031c8c10b043808e044841216687150224a1d0250085105470f025c717022030f021808b024859202181850a20a9e04142920a1810b249c592123848b103818506201860a181860448105496859402081320c4830f042c1030a387170c383090a242860a54185022418604141a90c241850a68103040c082020c1850208082041410b020c088022458f165079a020c40f0420108025008b1c5440e1e5048e1238308123c2b604181881e7829506140831c78189063c2950638eb00a2c10304381051250185045c1090414082020c186020c089042c0820208082042008b0c2008f020c28f06201860c3858e0a20117163c2880c2448b10241080c3c288021828602200820a2c28604140820208103020810b021418b1c7408602144090a2408f021818606181861024189040c08204141850214103020c186020879a024848e105018e103840b0c20108

def pair (i : ℕ) : ℕ × ℕ := let v := (word >>> (14*i)) % 16384; (v/128, v%128)

def valid (n j : ℕ) : Prop := 1 ≤ j ∧ 2*j+1 ≤ n ∧ n*(j+1) ≤ 32768 ∧
  (2*j+1).Prime ∧ (pc (n*(j+1)) - pc (n*j)).Prime

instance (n j : ℕ) : Decidable (valid n j) := by unfold valid; infer_instance

def verify (i : ℕ) : Bool :=
  let n := 42+2*i
  let w := pair i
  decide (w.1 < w.2 ∧ valid n w.1 ∧ valid n w.2)

def Verified (l r : ℕ) := ∀ i : ℕ, l ≤ i → i < r → verify i = true

theorem verifyBlock (l len : ℕ) (h : (List.range len).all (fun i => verify (l+i)) = true) :
    Verified l (l+len) := by
  intro i hi hj
  have H := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi] using H

theorem join {l m r : ℕ} (a : Verified l m) (b : Verified m r) : Verified l r := by
  intro i hi hj
  rcases lt_or_ge i m with h|h
  · exact a i hi h
  · exact b i h hj

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem part0 : Verified 0 236 := verifyBlock 0 236 (by decide +kernel)

theorem allBlocks : Verified 0 236 := part0

theorem convertHit (n j : ℕ) (h : valid n j) :
    1 ≤ j ∧ 2*j+1 ≤ n ∧ (2*j+1).Prime ∧
      (Nat.primeCounting (n*(j+1)) - Nat.primeCounting (n*j)).Prime := by
  obtain ⟨hj,le,hi,p,h⟩ := h
  have lo : n*j ≤ 32768 := (Nat.mul_le_mul_left n (Nat.le_succ j)).trans hi
  rw [correct _ hi,correct _ lo] at h
  exact ⟨hj,le,p,h⟩

theorem small : ∀ n : ℕ, 40 < n → n ≤ 512 → Even n →
    ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ 2*k+1 ≤ n ∧ (2*j+1).Prime ∧ (2*k+1).Prime ∧
      (Nat.primeCounting (n*(j+1)) - Nat.primeCounting (n*j)).Prime ∧
      (Nat.primeCounting (n*(k+1)) - Nat.primeCounting (n*k)).Prime := by
  rintro n lo hi ⟨t,ht⟩
  let i := t-21
  have il : i < 236 := by unfold i;omega
  have en : 42+2*i=n := by unfold i;omega
  have H := allBlocks i (Nat.zero_le _) il
  unfold verify at H
  simp only [en,decide_eq_true_eq] at H
  obtain ⟨lt,hj,hk⟩ := H
  obtain ⟨a,_,b,c⟩ := convertHit _ _ hj
  obtain ⟨_,d,e,f⟩ := convertHit _ _ hk
  exact ⟨_,_,a,lt,d,b,e,c,f⟩
end PrimeGrid

theorem OMA.solution : OMA.R_oeis_a239330_R1_H1_R1_H2_R1.H1 := PrimeGrid.small
