import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3_H1_R1
/-! Local certificates at a width-four seed. -/
open Finset
namespace WidthFour

def W (n : ℕ) := (n+1)*(n+2)*(n+3)*(n+4)

def test (p v : ℕ) : Prop :=
  ¬ p^(v+1) ∣ W 266617069739736572 ∧
  2*v ≤ ((Icc 1 31).filter fun j => p^j ≤ 2*(266617069739736572 % p^j)).card

theorem certificate {p : ℕ} (hp : p.Prime) (hd : p ∣ W 266617069739736572) :
    ∃ v, v < 31 ∧ test p v := by
  rw [show W 266617069739736572 =
      2^10*3^2*5^2*7*11*13*31*59*227*281*577*647*881*1733*5333*6791*17093*399283*499969*667781*1996417*1999871 by decide +kernel] at hd
  simp only [hp.dvd_mul,or_assoc] at hd
  rcases hd with d0|d1|d2|d3|d4|d5|d6|d7|d8|d9|d10|d11|d12|d13|d14|d15|d16|d17|d18|d19|d20|d21
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 2 by norm_num)).mp (hp.dvd_of_dvd_pow d0)
    subst p
    exact ⟨10,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 3 by norm_num)).mp (hp.dvd_of_dvd_pow d1)
    subst p
    exact ⟨2,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 5 by norm_num)).mp (hp.dvd_of_dvd_pow d2)
    subst p
    exact ⟨2,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 7 by norm_num)).mp d3
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 11 by norm_num)).mp d4
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 13 by norm_num)).mp d5
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 31 by norm_num)).mp d6
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 59 by norm_num)).mp d7
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 227 by norm_num)).mp d8
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 281 by norm_num)).mp d9
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 577 by norm_num)).mp d10
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 647 by norm_num)).mp d11
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 881 by norm_num)).mp d12
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 1733 by norm_num)).mp d13
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 5333 by norm_num)).mp d14
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 6791 by norm_num)).mp d15
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 17093 by norm_num)).mp d16
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 399283 by norm_num)).mp d17
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 499969 by norm_num)).mp d18
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 667781 by norm_num)).mp d19
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 1996417 by norm_num)).mp d20
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 1999871 by norm_num)).mp d21
    subst p
    exact ⟨1,by decide,by unfold test W; decide +kernel⟩

theorem transfer : ∀ n p : ℕ, p.Prime → p ∣ (n+1)*(n+2)*(n+3)*(n+4) →
    n ≡ 266617069739736572 [MOD p^31] →
    2 * ((n+1)*(n+2)*(n+3)*(n+4)).factorization p ≤
      ((Ico 1 (Nat.log p (2*n) + 1)).filter fun j => p^j ≤ 2*(n % p^j)).card := by
  intro n p hp hd hn
  have he : W n ≡ W 266617069739736572 [MOD p^31] :=
    (((hn.add_right 1).mul (hn.add_right 2)).mul (hn.add_right 3)).mul (hn.add_right 4)
  have pd : p ∣ p^31 := dvd_pow (dvd_refl _) (by decide)
  obtain ⟨v,hv,hnv,hc⟩ := certificate hp ((he.dvd_iff pd).mp hd)
  have cap : (W n).factorization p ≤ v := by
    by_contra! h
    exact hnv ((he.dvd_iff (pow_dvd_pow _ (show v+1 ≤ 31 from hv))).mp
      ((hp.pow_dvd_iff_le_factorization (show W n ≠ 0 by unfold W; positivity)).mpr h))
  refine le_trans (Nat.mul_le_mul_left 2 cap) (hc.trans (card_le_card ?_))
  intro j hj
  obtain ⟨hj,hcarry⟩ := mem_filter.mp hj
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  have eq : n % p^j = 266617069739736572 % p^j := hn.of_dvd (pow_dvd_pow p hi)
  rw [← eq] at hcarry
  have hlog := Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,Nat.lt_succ_of_le hlog⟩,hcarry⟩
end WidthFour

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R3_H1_R1.H1 := by
  exact WidthFour.transfer

