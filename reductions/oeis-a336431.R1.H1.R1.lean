import OMAReductions.R_oeis_a336431_R1

/-!
Binary subset sums give a direct practicality certificate for t with
2^a | t and 0 < t <= 2^a * 2^(a+1). The even and odd generalized
heptagonal branches each induce a permutation modulo 2^a. For
m=2^(a+1) with a>=4, centered representatives are in [-m,m).
Their reflection relation forces one to satisfy 5*|k| <= 4*m+3.
Thus every n with 7*m^2 <= 4*n <= 8*m^2 has a representation.
If m divides n, the even index 0 and a short odd index give two.
Two distinct parity representatives also work whenever both
heptagonal values are below n.

The divisor-gap criterion and the enumeration of paired divisors up
to the square root let the kernel count the finite prefix through 128
and certify every listed singleton, up through 5591. The residual
hypotheses cover numbers outside the bands and numbers inside the
bands without two dyadic representations.
-/

namespace PracticalHeptagonal

open OMA.S_oeis_a336431
open Finset

private theorem two_pow_injective : Function.Injective (fun i : ℕ => (2 : ℕ)^i) :=
  Nat.pow_right_injective (by decide)

theorem binary_basis (a m : ℕ) (hm : m < 2^(a+1)) :
    ∃ s : Finset ℕ, s ⊆ (range (a+1)).image (fun i : ℕ => 2^i) ∧ m=∑ x∈s,x := by
  induction a generalizing m with
  | zero =>
    have h : m < 2 := by simpa using hm
    interval_cases m
    · exact ⟨∅,by simp,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ a ih =>
    rw [pow_succ'] at hm
    have hsub : (range (a+1)).image (fun i : ℕ => 2^i) ⊆
        (range (a+1+1)).image (fun i : ℕ => 2^i) :=
      image_subset_image (range_mono (Nat.le_succ _))
    by_cases h : m < 2^(a+1)
    · obtain ⟨s,hs,hsm⟩ := ih m h
      exact ⟨s,hs.trans hsub,hsm⟩
    · obtain ⟨s,hs,hsm⟩ := ih (m-2^(a+1)) (by omega)
      have hnot : 2^(a+1)∉s := by
        intro hin
        obtain ⟨i,hi,he⟩ := mem_image.mp (hs hin)
        have hie : i=a+1 := two_pow_injective he
        exact (mem_range.mp hi).ne hie
      refine ⟨insert (2^(a+1)) s,insert_subset ?_ (hs.trans hsub),?_⟩
      · exact mem_image.mpr ⟨a+1,mem_range.mpr (by omega),rfl⟩
      · rw [sum_insert hnot]
        omega

private theorem binary_subset_divisors {a t : ℕ} (ht : t≠0) (hd : 2^a∣t) :
    (range (a+1)).image (fun i : ℕ => 2^i) ⊆ t.divisors := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow 2 (by simpa using mem_range.mp hi)).trans hd,ht⟩

private theorem odd_multiplier (a d : ℕ) (hd : Odd d) (hb : d≤2^(a+1)) :
    isPractical (2^a*d) := by
  have hdpos : 0 < d := by
    rcases hd with ⟨t,ht⟩
    omega
  have hn : 0 < 2^a*d := by positivity
  have hm : 0 < (2:ℕ)^a := by positivity
  refine ⟨hn,?_⟩
  intro m hmt
  by_cases hd1 : d=1
  · subst d
    simp only [Nat.mul_one] at hmt ⊢
    obtain ⟨s,hs,hsum⟩ := binary_basis a m (hmt.trans_lt (by rw [pow_succ']; omega))
    exact ⟨s,hs.trans (binary_subset_divisors (by positivity) dvd_rfl),hsum⟩
  have hdiv : m/d≤2^a := by
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_comm] using hmt
  obtain ⟨s,hs,hsum⟩ := binary_basis a (m%d) ((Nat.mod_lt _ hdpos).trans_le hb)
  obtain ⟨z,hz,hzsum⟩ := binary_basis a (m/d) (hdiv.trans_lt (by rw [pow_succ']; omega))
  let T := z.image (fun i : ℕ => d*i)
  have hdis : Disjoint s T := by
    refine disjoint_left.mpr fun x hxs hxT => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hxs)
    obtain ⟨y,_,he⟩ := mem_image.mp hxT
    have hdiv : d∣2^i := ⟨y,he.symm⟩
    obtain ⟨r,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    by_cases hr : r=0
    · simp [hr] at hd1
    · exact hd.not_two_dvd_nat (dvd_pow_self 2 hr)
  have sdiv : s ⊆ (2^a*d).divisors :=
    hs.trans (binary_subset_divisors hn.ne' (dvd_mul_right _ _))
  have zdiv : T ⊆ (2^a*d).divisors := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hz hy)
    have hpow : 2^i∣2^a := pow_dvd_pow 2 (by simpa using mem_range.mp hi)
    exact Nat.mem_divisors.mpr ⟨by simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left d hpow,hn.ne'⟩
  refine ⟨s∪T,union_subset sdiv zdiv,?_⟩
  rw [sum_union hdis]
  have hsumT : ∑ x∈T,x=d*(∑ x∈z,x) := by
    rw [show T=z.image (fun i : ℕ => d*i) from rfl,Finset.sum_image]
    · rw [mul_sum]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left hdpos hxy
  rw [hsumT,← hsum,← hzsum,Nat.mod_add_div]

theorem practical_of_dyadic_factor {a t : ℕ} (ht : 0 < t) (hd : 2^a∣t)
    (hb : t≤2^a*2^(a+1)) : isPractical t := by
  obtain ⟨b,d,hod,hfact⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
  have hab : a≤b := by
    have htwo := (Nat.coprime_two_left.mpr hod).pow_left a
    have hdiv : 2^a∣2^b := htwo.dvd_mul_right.mp (hfact ▸ hd)
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdiv
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hab
  have hsize : d≤2^(b+1) := by
    have hbd : 2^b*d≤2^b*2^(b+1) := by
      rw [← hfact]
      exact hb.trans (Nat.mul_le_mul hpow
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    exact Nat.le_of_mul_le_mul_left hbd (by positivity)
  rw [hfact]
  exact odd_multiplier b d hod hsize


end PracticalHeptagonal

namespace PracticalHeptagonal

theorem dyadic_cancel_odd (a : ℕ) {x y : ℤ} (hy : Odd y)
    (hd : (2:ℤ)^a ∣ x*y) : (2:ℤ)^a∣x := by
  obtain ⟨r,hr⟩ := hy
  have hc : IsCoprime (2:ℤ) y := ⟨-r,1,by rw [hr]; ring⟩
  exact (hc.pow_left (m := a)).dvd_of_dvd_mul_right hd

private theorem toNat_residue_lt {m : ℕ} (hm : 0 < m) (x : ℤ) :
    (x % (m : ℤ)).toNat < m := by
  have hmp : (0:ℤ) < m := by exact_mod_cast hm
  have hn := Int.emod_nonneg x hmp.ne'
  have hl := Int.emod_lt_of_pos x hmp
  have hc : (((x % (m : ℤ)).toNat : ℕ) : ℤ)=x % (m : ℤ) := Int.toNat_of_nonneg hn
  exact_mod_cast (hc ▸ hl)

theorem odd_quadratic_residue (a : ℕ) (B C L n : ℤ) (hB : Odd B) :
    ∃ x : ℤ, L≤x ∧ x < L+2^a ∧ 10*x^2+B*x+C ≡ n [ZMOD (2:ℤ)^a] := by
  let m := (2:ℕ)^a
  have hm : 0 < m := by positivity
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hmcast : (m:ℤ) = 2^a := by simp [m]
  let F (x : ℤ) := 10*x^2+B*x+C
  let f (z : Fin m) : Fin m :=
    ⟨(F ((z.val:ℤ)+L) % (m:ℤ)).toNat,toNat_residue_lt hm _⟩
  have residues {x y : ℤ} (h : (x % (m:ℤ)).toNat=(y % (m:ℤ)).toNat) :
      x % (m:ℤ) = y % (m:ℤ) := by
    have hc := congrArg (fun z : ℕ => (z : ℤ)) h
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg x hmz.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg y hmz.ne')] using hc
  have hinj : Function.Injective f := by
    intro x y he
    have hF : F ((x.val:ℤ)+L) ≡ F ((y.val:ℤ)+L) [ZMOD (m:ℤ)] :=
      residues (congrArg Fin.val he)
    have hd := Int.modEq_iff_dvd.mp hF
    have hprod : F ((y.val:ℤ)+L)-F ((x.val:ℤ)+L) =
        ((y.val:ℤ)-(x.val:ℤ))*(10*((y.val:ℤ)+L+((x.val:ℤ)+L))+B) := by
      dsimp [F]
      ring
    rw [hprod,hmcast] at hd
    have hodd : Odd (10*((y.val:ℤ)+L+((x.val:ℤ)+L))+B) := by
      obtain ⟨r,hr⟩ := hB
      exact ⟨5*((y.val:ℤ)+L+((x.val:ℤ)+L))+r,by rw [hr]; ring⟩
    have hdiff := dyadic_cancel_odd a hodd hd
    rw [← hmcast] at hdiff
    have heq : (x.val:ℤ) ≡ (y.val:ℤ) [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr hdiff
    have hx : (x.val:ℤ) < m := by exact_mod_cast x.isLt
    have hy : (y.val:ℤ) < m := by exact_mod_cast y.isLt
    change (x.val:ℤ) % (m:ℤ) = (y.val:ℤ) % (m:ℤ) at heq
    rw [Int.emod_eq_of_lt (by positivity) hx,Int.emod_eq_of_lt (by positivity) hy] at heq
    exact Fin.ext (by exact_mod_cast heq)
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hinj
    ⟨(n%(m:ℤ)).toNat,toNat_residue_lt hm _⟩
  have hr : F ((z.val:ℤ)+L) ≡ n [ZMOD (m:ℤ)] :=
    residues (congrArg Fin.val hz)
  have hzlo : (0:ℤ)≤z.val := by positivity
  have hzhi : (z.val:ℤ) < m := by exact_mod_cast z.isLt
  refine ⟨(z.val:ℤ)+L,by omega,?_,?_⟩
  · rw [← hmcast]
    omega
  · rwa [← hmcast]

theorem heptagonal_twice (k : ℤ) :
    2*(k*(5*k-3)/2)=k*(5*k-3) := by
  have hz := Int.emod_two_eq_zero_or_one k
  have hd : (2:ℤ)∣k*(5*k-3) := by
    rcases hz with h | h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
    · have h' : (5*k-3)%2=0 := by omega
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h') _
  omega

theorem two_parity_representatives (a : ℕ) (n : ℤ) :
    let m := (2:ℤ)^(a+1)
    ∃ k l : ℤ, -m≤k ∧ k < m ∧ -m≤l ∧ l < m ∧ Even k ∧ Odd l ∧
      k*(5*k-3)/2≡n [ZMOD m] ∧ l*(5*l-3)/2≡n [ZMOD m] := by
  let m := (2:ℤ)^(a+1)
  let L := -(2:ℤ)^a
  obtain ⟨x,hxl,hxr,hxe⟩ := odd_quadratic_residue (a+1) (-3) 0 L n (by decide)
  obtain ⟨y,hyl,hyr,hye⟩ := odd_quadratic_residue (a+1) 7 1 L n (by decide)
  have hm : m=2*(2:ℤ)^a := by dsimp [m]; rw [pow_succ']
  change L≤x at hxl
  change x < L+m at hxr
  change L≤y at hyl
  change y < L+m at hyr
  have hx_eq : (2*x)*(5*(2*x)-3)/2=10*x^2-3*x := by
    have hh := heptagonal_twice (2*x)
    nlinarith only [hh]
  have hy_eq : (2*y+1)*(5*(2*y+1)-3)/2=10*y^2+7*y+1 := by
    have hh := heptagonal_twice (2*y+1)
    nlinarith only [hh]
  dsimp [L] at hxl hxr hyl hyr
  refine ⟨2*x,2*y+1,by omega,by omega,by omega,by omega,
    ⟨x,by ring⟩,⟨y,by ring⟩,?_,?_⟩
  · rw [hx_eq]
    simpa only [mul_neg,neg_mul,add_zero,sub_eq_add_neg] using hxe
  · rw [hy_eq]
    exact hye

end PracticalHeptagonal

namespace PracticalHeptagonal

open OMA.S_oeis_a336431

theorem heptagonal_ge_abs (k : ℤ) : |k| ≤ k*(5*k-3)/2 := by
  have ht := heptagonal_twice k
  by_cases hk : 0 ≤ k
  · rw [abs_of_nonneg hk]
    by_cases hz : k=0
    · simp [hz]
    · have h := mul_nonneg hk (show 0 ≤ 5*k-5 by omega)
      nlinarith only [ht,h]
  · rw [abs_of_neg (by omega)]
    have h := mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -5*k+1 by omega)
    nlinarith only [ht,h]

theorem finite_heptagonal_indices (n : ℕ) : (heptagonalIndices n).Finite := by
  refine (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset ?_
  intro k hk
  obtain ⟨t,_,he⟩ := hk
  have ht0 : (0:ℤ) ≤ t := by positivity
  have hab := heptagonal_ge_abs k
  exact abs_le.mp (by omega : |k| ≤ (n:ℤ))

private theorem shift_short_interval {m k : ℤ} (_hm : 4 ≤ m) (hl : -m ≤ k) (hr : k < m)
    (hbad : 4*m+3 < 5*|k|) :
    ∃ z t : ℤ, z=k+2*m*t ∧ 4*m+3 < 5*z ∧ 5*z < 6*m-3 := by
  by_cases hk : 0 ≤ k
  · rw [abs_of_nonneg hk] at hbad
    exact ⟨k,0,by ring,hbad,by omega⟩
  · rw [abs_of_neg (by omega)] at hbad
    exact ⟨k+2*m,1,by ring,by omega,by omega⟩

private theorem not_both_long {m k l : ℤ} (hm : 4 ≤ m)
    (hkl : -m ≤ k) (hkr : k < m) (hll : -m ≤ l) (hlr : l < m)
    (hdiv : 2*m ∣ 5*(k+l)-3) : 5*|k| ≤ 4*m+3 ∨ 5*|l| ≤ 4*m+3 := by
  by_contra! h
  obtain ⟨z,s,hz,hzl,hzr⟩ := shift_short_interval hm hkl hkr h.1
  obtain ⟨u,t,hu,hul,hur⟩ := shift_short_interval hm hll hlr h.2
  have hD : 2*m ∣ 5*(z+u)-3 := by
    have hh : 5*(z+u)-3=(5*(k+l)-3)+2*m*(5*(s+t)) := by rw [hz,hu]; ring
    rw [hh]
    exact dvd_add hdiv (dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := hD
  have hlv : 4 < v := by
    by_contra! hvle
    have hh := Int.mul_le_mul_of_nonneg_left hvle (show 0 ≤ 2*m by omega)
    omega
  have hrv : v < 6 := by
    by_contra! hvge
    have hh := Int.mul_le_mul_of_nonneg_left hvge (show 0 ≤ 2*m by omega)
    omega
  have hv5 : v=5 := by omega
  rw [hv5] at hv
  omega

theorem short_dyadic_representative (a : ℕ) (ha : 4 ≤ a) (n : ℤ) :
    let m := (2:ℤ)^(a+1)
    ∃ k : ℤ, k*(5*k-3)/2≡n [ZMOD m] ∧ 5*|k| ≤ 4*m+3 := by
  let m := (2:ℤ)^(a+1)
  have hm : 4 ≤ m := by
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 2 ≤ a+1)
  obtain ⟨k,l,hkl,hkr,hll,hlr,hke,hlo,hkn,hln⟩ := two_parity_representatives a n
  have hek := heptagonal_twice k
  have hel := heptagonal_twice l
  have hEq : 2*(k*(5*k-3)/2-l*(5*l-3)/2)=(5*(k+l)-3)*(k-l) := by
    nlinarith only [hek,hel]
  have hdiff : m ∣ k*(5*k-3)/2-l*(5*l-3)/2 := Int.modEq_iff_dvd.mp (hln.trans hkn.symm)
  have hD : 2*m ∣ (5*(k+l)-3)*(k-l) := by
    rw [← hEq]
    exact Int.mul_dvd_mul_left 2 hdiff
  have hodd : Odd (k-l) := by
    obtain ⟨x,hx⟩ := hke
    obtain ⟨y,hy⟩ := hlo
    exact ⟨x-y-1,by rw [hx,hy]; ring⟩
  have hm2 : 2*m=(2:ℤ)^(a+1+1) := (pow_succ' (2:ℤ) (a+1)).symm
  rw [hm2] at hD
  have hd := dyadic_cancel_odd (a+1+1) hodd hD
  rw [← hm2] at hd
  rcases not_both_long hm hkl hkr hll hlr hd with h | h
  · exact ⟨k,hkn,h⟩
  · exact ⟨l,hln,h⟩

theorem index_of_dyadic_congruence (n a : ℕ) (k : ℤ)
    (hhi : n ≤ 2*((2:ℕ)^(a+1))^2)
    (hmod : k*(5*k-3)/2≡(n:ℤ) [ZMOD (2:ℤ)^(a+1)])
    (hkn : k*(5*k-3)/2 < (n:ℤ)) : k∈heptagonalIndices n := by
  let m := (2:ℤ)^(a+1)
  let H := k*(5*k-3)/2
  have hH0 : 0 ≤ H := (abs_nonneg k).trans (heptagonal_ge_abs k)
  change H < (n:ℤ) at hkn
  let t := ((n:ℤ)-H).toNat
  have htZ : (t:ℤ)=(n:ℤ)-H := Int.toNat_of_nonneg (by omega)
  have htpos : 0 < t := by exact_mod_cast (show (0:ℤ) < (t:ℤ) by omega)
  have htdivZ : m ∣ (t:ℤ) := by rw [htZ]; exact Int.modEq_iff_dvd.mp hmod
  have htdiv : (2:ℕ)^(a+1) ∣ t := by
    dsimp [m] at htdivZ
    exact_mod_cast htdivZ
  have htbig : t ≤ (2:ℕ)^(a+1)*2^(a+1+1) := by
    have hhi' : (n:ℤ) ≤ 2*m^2 := by dsimp [m]; exact_mod_cast hhi
    have hh : (t:ℤ) ≤ m*(2*m) := by rw [htZ]; nlinarith only [hH0,hhi']
    dsimp [m] at hh
    rw [← pow_succ' (2:ℤ) (a+1)] at hh
    exact_mod_cast hh
  exact ⟨t,practical_of_dyadic_factor htpos htdiv htbig,by dsimp [H] at htZ; omega⟩

private theorem short_index_below (n a : ℕ) (k : ℤ) (ha : 4 ≤ a)
    (hlo : 7*((2:ℕ)^(a+1))^2 ≤ 4*n)
    (hk : 5*|k| ≤ 4*(2:ℤ)^(a+1)+3) :
    k*(5*k-3)/2 < (n:ℤ) := by
  let m := (2:ℤ)^(a+1)
  have hmz : 32 ≤ m := by
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 5 ≤ a+1)
  change 5*|k| ≤ 4*m+3 at hk
  let H := k*(5*k-3)/2
  have hH0 : 0 ≤ H := (abs_nonneg k).trans (heptagonal_ge_abs k)
  have hsquare : (5*|k|)^2 ≤ (4*m+3)^2 :=
    pow_le_pow_left₀ (by positivity) hk 2
  have hminus : -k ≤ |k| := by simpa only [abs_neg] using le_abs_self (-k)
  have habs : |k|^2=k^2 := sq_abs k
  have hquad : 10*H ≤ 16*m^2+36*m+18 := by
    have htwo := heptagonal_twice k
    change 2*H=k*(5*k-3) at htwo
    nlinarith only [htwo,hsquare,habs,hminus,hk]
  have hm_lin := mul_le_mul_of_nonneg_left hmz (by omega : 0 ≤ m)
  have hstrict : 4*(16*m^2+36*m+18) < 70*m^2 := by
    nlinarith only [hm_lin,hmz]
  have hlo' : (7*m^2:ℤ) ≤ 4*n := by
    dsimp [m]
    exact_mod_cast hlo
  omega

theorem dyadic_band_nonempty (n a : ℕ) (ha : 4 ≤ a)
    (hlo : 7*((2:ℕ)^(a+1))^2 ≤ 4*n) (hhi : n ≤ 2*((2:ℕ)^(a+1))^2) :
    (heptagonalIndices n).Nonempty := by
  obtain ⟨k,hmod,hk⟩ := short_dyadic_representative a ha n
  exact ⟨k,index_of_dyadic_congruence n a k hhi hmod (short_index_below n a k ha hlo hk)⟩

theorem dyadic_multiple_two_indices (n a : ℕ) (ha : 4 ≤ a) (hn : 0 < n)
    (hlo : 7*((2:ℕ)^(a+1))^2 ≤ 4*n) (hhi : n ≤ 2*((2:ℕ)^(a+1))^2)
    (hd : (2:ℕ)^(a+1) ∣ n) :
    (0:ℤ)∈heptagonalIndices n ∧ ∃ k∈heptagonalIndices n, Odd k := by
  let m := (2:ℤ)^(a+1)
  have hm : 32 ≤ m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 5 ≤ a+1)
  have hdZ : m ∣ (n:ℤ) := by dsimp [m]; exact_mod_cast hd
  have hn0 : (0:ℤ)≡n [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using hdZ)
  have h0mod : (0:ℤ)*(5*0-3)/2≡n [ZMOD m] := by simpa using hn0
  have h0lt : (0:ℤ)*(5*0-3)/2 < (n:ℤ) := by norm_num; exact_mod_cast hn
  refine ⟨index_of_dyadic_congruence n a 0 hhi h0mod h0lt,?_⟩
  obtain ⟨_,k,_,_,hkl,hkr,_,hodd,_,hmod⟩ := two_parity_representatives a n
  have hv : m ∣ k*(5*k-3)/2 := by
    have hh := Int.modEq_iff_dvd.mp (hn0.trans hmod.symm)
    simpa using hh
  have hp : 2*m ∣ (5*k-3)*k := by
    rw [mul_comm (5*k-3),← heptagonal_twice]
    exact Int.mul_dvd_mul_left 2 hv
  have hm2 : 2*m=(2:ℤ)^(a+1+1) := (pow_succ' (2:ℤ) (a+1)).symm
  rw [hm2] at hp
  have hD := dyadic_cancel_odd (a+1+1) hodd hp
  rw [← hm2] at hD
  obtain ⟨z,hz⟩ := hD
  change -m ≤ k at hkl
  change k < m at hkr
  have hzlo : -2 ≤ z := by
    by_contra! h
    have hh := Int.mul_le_mul_of_nonneg_left (show z ≤ -3 by omega) (show 0 ≤ 2*m by omega)
    omega
  have hzhi : z ≤ 2 := by
    by_contra! h
    have hh := Int.mul_le_mul_of_nonneg_left (show 3 ≤ z by omega) (show 0 ≤ 2*m by omega)
    omega
  have hk : 5*|k| ≤ 4*m+3 := by
    have hL := Int.mul_le_mul_of_nonneg_left hzlo (show 0 ≤ 2*m by omega)
    have hR := Int.mul_le_mul_of_nonneg_left hzhi (show 0 ≤ 2*m by omega)
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg hk0]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  exact ⟨k,index_of_dyadic_congruence n a k hhi hmod (short_index_below n a k ha hlo hk),hodd⟩

end PracticalHeptagonal

namespace PracticalHeptagonal

open Finset OMA.S_oeis_a336431

theorem dense_sums_from_caps (D : Finset ℕ) (T : ℕ)
    (h : ∀ m ≤ T, m ≤ ∑ d ∈ D.filter (· ≤ m),d) :
    ∀ m ≤ T, ∃ s : Finset ℕ, s ⊆ D ∧ m=∑ d∈s,d := by
  have buildPrefix (r : ℕ) :
      ∀ m ≤ T, m ≤ ∑ d ∈ D.filter (· ≤ r),d →
      ∃ s : Finset ℕ, s ⊆ D.filter (· ≤ r) ∧ m=∑ d∈s,d := by
    induction r with
    | zero =>
      intro m _ hm
      have hsum : ∑ d ∈ D.filter (· ≤ 0),d = 0 := by
        apply sum_eq_zero
        intro d hd
        exact Nat.le_zero.mp (mem_filter.mp hd).2
      rw [hsum] at hm
      have hm0 : m=0 := by omega
      subst m
      exact ⟨∅,by simp,by simp⟩
    | succ r ih =>
      intro m hmT hsize
      let S := D.filter (· ≤ r)
      have hsub : S ⊆ D.filter (· ≤ r+1) := by
        intro d hd
        obtain ⟨hdD,hdr⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hdD,by omega⟩
      by_cases hmS : m ≤ ∑ d∈S,d
      · obtain ⟨s,hs,he⟩ := ih m hmT hmS
        exact ⟨s,hs.trans hsub,he⟩
      have hnext : r+1∈D := by
        by_contra hn
        have hEq : D.filter (· ≤ r+1)=S := by
          ext d
          simp only [mem_filter,S]
          constructor
          · rintro ⟨hd,hdr⟩
            exact ⟨hd,by
              by_contra! hgt
              have e : d=r+1 := by omega
              exact hn (e ▸ hd)⟩
          · rintro ⟨hd,hdr⟩
            exact ⟨hd,by omega⟩
        exact hmS (hEq ▸ hsize)
      have hmr : r+1 ≤ m := by
        by_contra! hlt
        have hle : (D.filter (· ≤ m)) ⊆ S := by
          intro d hd
          obtain ⟨hdD,hdm⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨hdD,by omega⟩
        exact hmS ((h m hmT).trans (sum_le_sum_of_subset_of_nonneg hle (by simp)))
      have hEq : D.filter (· ≤ r+1)=insert (r+1) S := by
        ext d
        simp only [mem_filter,mem_insert,S]
        constructor
        · rintro ⟨hd,hdr⟩
          by_cases h : d=r+1
          · exact Or.inl h
          · exact Or.inr ⟨hd,by omega⟩
        · rintro (rfl | ⟨hd,hdr⟩)
          · exact ⟨hnext,le_refl _⟩
          · exact ⟨hd,by omega⟩
      have hnot : r+1∉S := fun hh => (Nat.not_succ_le_self r) (mem_filter.mp hh).2
      rw [hEq,sum_insert hnot] at hsize
      have hremain : m-(r+1) ≤ ∑ d∈S,d := by omega
      obtain ⟨s,hs,he⟩ := ih (m-(r+1)) (by omega) hremain
      have hnot' : r+1∉s := fun hh => hnot (hs hh)
      refine ⟨insert (r+1) s,?_ ,?_⟩
      · rw [hEq]
        exact insert_subset_insert _ hs
      · rw [sum_insert hnot']
        omega
  intro m hm
  obtain ⟨s,hs,he⟩ := buildPrefix m m hm (h m hm)
  exact ⟨s,hs.trans (filter_subset _ _),he⟩

theorem practical_iff_caps (t : ℕ) : isPractical t ↔
    0 < t ∧ ∀ m ≤ t, m ≤ ∑ d∈t.divisors.filter (· ≤ m),d := by
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,?_⟩
    intro m hm
    obtain ⟨s,hs,he⟩ := h m hm
    have hsub : s⊆t.divisors.filter (· ≤ m) := by
      intro d hd
      refine mem_filter.mpr ⟨hs hd,?_⟩
      rw [he]
      exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub (by simp)
    exact he.trans_le hh
  · rintro ⟨ht,h⟩
    exact ⟨ht,dense_sums_from_caps t.divisors t h⟩

private theorem caps_iff_gaps (D : Finset ℕ) (T : ℕ)
    (hT : T ≤ ∑ d∈D,d) :
    (∀ m ≤ T, m ≤ ∑ d∈D.filter (· ≤ m),d) ↔
      (∀ d∈D, (∑ e∈D.filter (· < d),e) < T →
        d ≤ (∑ e∈D.filter (· < d),e)+1) := by
  constructor
  · intro h d hd hlt
    let C := ∑ e∈D.filter (· < d),e
    change C < T at hlt
    change d ≤ C+1
    by_contra! hbad
    have hsub : D.filter (· ≤ C+1) ⊆ D.filter (· < d) := by
      intro e he
      obtain ⟨heD,heC⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heD,heC.trans_lt hbad⟩
    have hh := (h (C+1) (by omega)).trans (sum_le_sum_of_subset_of_nonneg hsub (by simp))
    exact (Nat.not_succ_le_self C) hh
  · intro h m hm
    by_contra! hbad
    let E := D.filter (m < ·)
    have hE : E.Nonempty := by
      by_contra hz
      have hsub : D ⊆ D.filter (· ≤ m) := by
        intro e he
        refine mem_filter.mpr ⟨he,?_⟩
        by_contra! hgt
        exact hz ⟨e,mem_filter.mpr ⟨he,hgt⟩⟩
      exact (not_le_of_gt hbad) ((hm.trans hT).trans
        (sum_le_sum_of_subset_of_nonneg hsub (by simp)))
    let d := E.min' hE
    have hdE : d∈E := min'_mem E hE
    obtain ⟨hdD,hdm⟩ := mem_filter.mp hdE
    have hEq : D.filter (· < d)=D.filter (· ≤ m) := by
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨heD,helt⟩
        refine ⟨heD,?_⟩
        by_contra! hgt
        exact (not_le_of_gt helt) (min'_le E e (mem_filter.mpr ⟨heD,hgt⟩))
      · rintro ⟨heD,hele⟩
        exact ⟨heD,hele.trans_lt hdm⟩
    have hh := h d hdD
    rw [hEq] at hh
    have hdle := hh (hbad.trans_le hm)
    omega

theorem practical_iff_divisor_gaps (t : ℕ) : isPractical t ↔
    0 < t ∧ ∀ d∈t.divisors, (∑ e∈t.divisors.filter (· < d),e) < t →
      d ≤ (∑ e∈t.divisors.filter (· < d),e)+1 := by
  rw [practical_iff_caps]
  constructor
  · rintro ⟨ht,h⟩
    have hT : t ≤ ∑ d∈t.divisors,d :=
      single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl,ht.ne'⟩)
    exact ⟨ht,(caps_iff_gaps t.divisors t hT).mp h⟩
  · rintro ⟨ht,h⟩
    have hT : t ≤ ∑ d∈t.divisors,d :=
      single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl,ht.ne'⟩)
    exact ⟨ht,(caps_iff_gaps t.divisors t hT).mpr h⟩

end PracticalHeptagonal

namespace PracticalHeptagonal

open Finset OMA.S_oeis_a336431

private theorem fast_divisor_pairs (n : ℕ) :
    ((Icc 1 n.sqrt).filter (· ∣ n)).biUnion (fun d => {d,n/d}) = n.divisors := by
  by_cases hn : n=0
  · subst n
    simp
  ext d
  simp only [mem_biUnion,mem_filter,mem_Icc,mem_insert,mem_singleton,Nat.mem_divisors]
  constructor
  · rintro ⟨e,⟨⟨he,_⟩,hd⟩,rfl | rfl⟩
    · exact ⟨hd,hn⟩
    · refine ⟨?_,hn⟩
      obtain ⟨r,hr⟩ := hd
      rw [hr,Nat.mul_div_cancel_left _ (by omega)]
      exact dvd_mul_left _ _
  · rintro ⟨⟨q,hq⟩,_⟩
    have hdpos : 1 ≤ d := by
      by_contra! h
      interval_cases d
      simp_all
    have hqpos : 1 ≤ q := by
      by_contra! h
      interval_cases q
      simp_all
    rcases Nat.le_sqrt_of_eq_mul hq with hl | hr
    · exact ⟨d,⟨⟨hdpos,hl⟩,⟨q,hq⟩⟩,Or.inl rfl⟩
    · refine ⟨q,⟨⟨hqpos,hr⟩,⟨d,by simpa [Nat.mul_comm] using hq⟩⟩,Or.inr ?_⟩
      rw [hq,Nat.mul_comm d q,Nat.mul_div_cancel_left _ (by omega)]

private theorem matching_index_filter (n B : ℕ)
    (hbound : 2*(n:ℤ) ≤ ((B:ℤ)+1)*(5*((B:ℤ)+1)-3)) :
    heptagonalIndices n = ((Icc (-(B:ℤ)) B).filter (fun k =>
      let v := (n:ℤ)-k*(5*k-3)/2
      let D := ((Icc 1 v.toNat.sqrt).filter (· ∣ v.toNat)).biUnion (fun d => {d,v.toNat/d})
      0 < v ∧ ∀ d∈D, (∑ e∈D.filter (· < d),e) < v.toNat →
        d ≤ (∑ e∈D.filter (· < d),e)+1) : Set ℤ) := by
  ext k
  simp only [Finset.mem_coe,mem_filter,mem_Icc]
  constructor
  · rintro ⟨t,ht,he⟩
    have htZ : (0:ℤ) < t := by exact_mod_cast ht.1
    have htwice := heptagonal_twice k
    have hB0 : 0 ≤ (B:ℤ) := by positivity
    have hlow : (0:ℤ) ≤ 5*((B:ℤ)+1)-3 := by omega
    have hklo : -(B:ℤ) ≤ k := by
      by_contra! h
      have hprod := mul_le_mul (show (B:ℤ)+1 ≤ -k by omega)
        (show 5*((B:ℤ)+1)-3 ≤ -5*k+3 by omega) hlow (show (0:ℤ) ≤ -k by omega)
      nlinarith only [hprod,htwice,he,htZ,hbound]
    have hkhi : k ≤ (B:ℤ) := by
      by_contra! h
      have hprod := mul_le_mul (show (B:ℤ)+1 ≤ k by omega)
        (show 5*((B:ℤ)+1)-3 ≤ 5*k-3 by omega) hlow (show (0:ℤ) ≤ k by omega)
      nlinarith only [hprod,htwice,he,htZ,hbound]
    have hx : (n:ℤ)-k*(5*k-3)/2=(t:ℤ) := by omega
    refine ⟨⟨hklo,hkhi⟩,?_⟩
    rw [hx]
    refine ⟨htZ,?_⟩
    simpa only [Int.toNat_natCast,fast_divisor_pairs] using
        ((practical_iff_divisor_gaps t).mp ht).2
  · rintro ⟨_,hpos,hgap⟩
    let v := (n:ℤ)-k*(5*k-3)/2
    change 0 < v at hpos
    let t := v.toNat
    have htZ : (t:ℤ)=v := Int.toNat_of_nonneg hpos.le
    have ht : 0 < t := by exact_mod_cast (show (0:ℤ) < (t:ℤ) by omega)
    have hp : isPractical t := (practical_iff_divisor_gaps _).mpr ⟨ht,by
      simpa only [fast_divisor_pairs] using hgap⟩
    dsimp [v] at htZ
    exact ⟨t,hp,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small_counts :
    ∀ n : Fin 129, 0 < n.val →
    let S := (Icc (-7:ℤ) 7).filter fun k =>
      let v := (n.val:ℤ)-k*(5*k-3)/2
      let D := ((Icc 1 v.toNat.sqrt).filter (· ∣ v.toNat)).biUnion (fun d => {d,v.toNat/d})
      0 < v ∧ ∀ d∈D, (∑ e∈D.filter (· < d),e) < v.toNat →
        d ≤ (∑ e∈D.filter (· < d),e)+1
    0 < S.card ∧ (S.card=1 ↔ n.val∈singletons) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem listed_counts :
    ∀ n∈singletons, n ≤ 5591 ∧
    ((Icc (-47:ℤ) 47).filter (fun k =>
      let v := (n:ℤ)-k*(5*k-3)/2
      let D := ((Icc 1 v.toNat.sqrt).filter (· ∣ v.toNat)).biUnion (fun d => {d,v.toNat/d})
      0 < v ∧ ∀ d∈D, (∑ e∈D.filter (· < d),e) < v.toNat →
        d ≤ (∑ e∈D.filter (· < d),e)+1)).card=1 := by
  decide +kernel

theorem finite_counts {n : ℕ} (hn : 0 < n) (hb : n ≤ 128) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard=1 ↔ n∈singletons) := by
  have hnZ : (n:ℤ) ≤ 128 := by exact_mod_cast hb
  rw [matching_index_filter n 7 (by norm_num; omega),Set.ncard_coe_finset]
  exact small_counts ⟨n,by omega⟩ hn

theorem all_listed_singletons {n : ℕ} (hn : n∈singletons) : (heptagonalIndices n).ncard=1 := by
  obtain ⟨hb,hc⟩ := listed_counts n hn
  have hnZ : (n:ℤ) ≤ 5591 := by exact_mod_cast hb
  rw [matching_index_filter n 47 (by norm_num; omega),Set.ncard_coe_finset]
  exact hc

end PracticalHeptagonal

namespace OMA.R_oeis_a336431_R1_H1_R1

open OMA.S_oeis_a336431 PracticalHeptagonal

private theorem not_single_from_distinct {n : ℕ} {k l : ℤ}
    (hk : k∈heptagonalIndices n) (hl : l∈heptagonalIndices n) (hne : k≠l) :
    (heptagonalIndices n).ncard≠1 := by
  intro hc
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp hc
  rw [hx,Set.mem_singleton_iff] at hk hl
  exact hne (hk.trans hl.symm)

def H1 : Prop := ∀ n : ℕ, 128 < n → n∉singletons →
    (¬ ∃ a : ℕ, 4 ≤ a ∧ 7*((2:ℕ)^(a+1))^2 ≤ 4*n ∧ n ≤ 2*((2:ℕ)^(a+1))^2) →
    1 < (heptagonalIndices n).ncard

def H2 : Prop := ∀ n a : ℕ, 128 < n → n∉singletons →
    4 ≤ a → 7*((2:ℕ)^(a+1))^2 ≤ 4*n → n ≤ 2*((2:ℕ)^(a+1))^2 →
    ¬ (2:ℕ)^(a+1) ∣ n →
    (¬ ∃ k l : ℤ, Even k ∧ Odd l ∧
      k*(5*k-3)/2≡(n:ℤ) [ZMOD (2:ℤ)^(a+1)] ∧ l*(5*l-3)/2≡(n:ℤ) [ZMOD (2:ℤ)^(a+1)] ∧
      k*(5*k-3)/2 < (n:ℤ) ∧ l*(5*l-3)/2 < (n:ℤ)) →
    (heptagonalIndices n).ncard≠1

theorem main : H1 → H2 → OMA.R_oeis_a336431_R1.H1 := by
  intro houtside hinside n hn
  by_cases hfin : n ≤ 128
  · exact finite_counts hn hfin
  by_cases hmem : n∈singletons
  · simp [all_listed_singletons hmem,hmem]
  have hcard {a : ℕ} (hlo : 4 ≤ a) (hband : 7*((2:ℕ)^(a+1))^2 ≤ 4*n)
      (hhi : n ≤ 2*((2:ℕ)^(a+1))^2) : 0 < (heptagonalIndices n).ncard :=
    (Set.ncard_pos (finite_heptagonal_indices n)).mpr (dyadic_band_nonempty n a hlo hband hhi)
  by_cases hband : ∃ a : ℕ, 4 ≤ a ∧ 7*((2:ℕ)^(a+1))^2 ≤ 4*n ∧ n ≤ 2*((2:ℕ)^(a+1))^2
  · obtain ⟨a,ha,hlo,hhi⟩ := hband
    refine ⟨hcard ha hlo hhi, iff_of_false ?_ hmem⟩
    by_cases hd : (2:ℕ)^(a+1) ∣ n
    · obtain ⟨hzero,k,hk,hodd⟩ := dyadic_multiple_two_indices n a ha hn hlo hhi hd
      exact not_single_from_distinct hk hzero (by
        rintro rfl
        exact (by decide : ¬ Odd (0:ℤ)) hodd)
    by_cases hp : ∃ k l : ℤ, Even k ∧ Odd l ∧
      k*(5*k-3)/2≡(n:ℤ) [ZMOD (2:ℤ)^(a+1)] ∧ l*(5*l-3)/2≡(n:ℤ) [ZMOD (2:ℤ)^(a+1)] ∧
      k*(5*k-3)/2 < (n:ℤ) ∧ l*(5*l-3)/2 < (n:ℤ)
    · obtain ⟨k,l,he,ho,hk,hl,hkn,hln⟩ := hp
      exact not_single_from_distinct
        (index_of_dyadic_congruence n a k hhi hk hkn)
        (index_of_dyadic_congruence n a l hhi hl hln) (by
          intro h
          obtain ⟨x,hx⟩ := he
          obtain ⟨y,hy⟩ := ho
          omega)
    · exact hinside n a (by omega) hmem ha hlo hhi hd hp
  · have hh := houtside n (by omega) hmem hband
    exact ⟨by omega, iff_of_false (by omega) hmem⟩

end OMA.R_oeis_a336431_R1_H1_R1
