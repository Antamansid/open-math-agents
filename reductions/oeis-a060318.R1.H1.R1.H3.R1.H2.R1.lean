import OMAReductions.R_oeis_a060318_R1_H1_R1_H3_R1

/-! Simultaneous exclusions at both ends of a period. As n is odd,
subtracting one only changes the units digit. Neither sign can have
an offset below seven in the assigned residue classes. -/
namespace OMA.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1

private theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pp : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp ih.symm
    have e : 4^(3^d) = 1+3^(d+1)*v := by omega
    rw [pow_succ 3 d,pow_mul,e]
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (1+3^(d+1)*v)^3 from Nat.succ_le_of_lt (by positivity))).mpr
    refine ⟨v+3^(d+1)*v^2+3^(d+1)*3^d*v^3,?_⟩
    rw [show (1+3^(d+1)*v)^3 = 1 + 3^(d+1+1)*(v+3^(d+1)*v^2+3^(d+1)*3^d*v^3) by
      rw [pow_succ 3 (d+1),pow_succ 3 d]; ring]
    omega


private theorem at_digit {x a i : ℕ} (e : x ≡ a [MOD 3^(i+1)]) :
    x / 3^i % 3 = a / 3^i % 3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_succ]
  exact congrArg (fun z => z / 3^i) (show x % 3^(i+1)=a % 3^(i+1) from e)


private theorem period (d k : ℕ) : 2^(2*3^d*k) ≡ 1 [MOD 3^(d+1)] := by
  rw [pow_mul 2 _ k,pow_mul 2 2,show 2^2=4 by decide]
  simpa only [one_pow] using (per d).pow k

private theorem back {n r d k : ℕ} (e : n+r=2*3^d*k) (hd : 59 ≤ d)
    (i : ℕ) (hi : i < 60) :
    2^n / 3^i % 3 = ((3^64+1)/2)^r / 3^i % 3 := by
  have unit : 2*((3^64+1)/2) ≡ 1 [MOD 3^(i+1)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 (show i+1 ≤ 64 by omega))
      (show 2*((3^64+1)/2) ≡ 1 [MOD 3^64] by decide)
  have g : 2^(n+r) ≡ 1 [MOD 3^(i+1)] := by
    rw [e]
    exact (period d k).of_dvd (pow_dvd_pow _ (by omega))
  apply at_digit
  have u := (unit.pow r).mul_left (2^n)
  rw [mul_pow,one_pow,mul_one,← mul_assoc,← pow_add] at u
  exact u.symm.trans (by simpa only [one_mul] using g.mul_right (((3^64+1)/2)^r))

private theorem hit {n i : ℕ} (p : 0 < i) (h : 2^n / 3^i % 3 = 2) :
    2 ∈ Nat.digits 3 (2^n-1) := by
  have nd : ¬ 3 ∣ 2^n := fun d => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  have no : ¬ 3^i ∣ 2^n := fun d => nd ((dvd_pow_self _ p.ne').trans d)
  have m := Nat.mod_add_div (2^n) (3^i)
  have r := Nat.mod_lt (2^n) (by positivity : 0 < 3^i)
  rw [Nat.dvd_iff_mod_eq_zero] at no
  have eq : (2^n-1)/3^i = 2^n/3^i := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm];omega
    · rw [mul_comm,mul_add,mul_one];omega
  apply OMA.R_oeis_a060318_R1_H1_R1_H3_R1.two_digit i
  rwa [eq]

def H1 : Prop := ∀ r : ℕ, Odd r → 7 ≤ r → r < 2*3^19 →
  (∃ i < 60, 0 < i ∧ 2^r / 3^i % 3 = 2) ∧
  (∃ i < 60, 0 < i ∧ ((3^64+1)/2)^r / 3^i % 3 = 2)

def H2 : Prop := ∀ n : ℕ, Odd n → n % 118098 ∈ ([157,5017,5989,7933,8905,22513,23485,25429,26401,31261,32233,34177,35149,35635,38551,44383,47299,61879,64795,70627,73543,75973,78889,84721,87637,102217,105133,110965,113881,114367,115339,117283,1619,3077,6479,7937,10853,12311,16199,21059,25433,27863,32237,37097,40985,42443,45359,46817,50219,51677,55565,59939,64799,71603,72089,84725,85211,86183,86669,99305,99791,106595,111455,115829,1151,3581,5039,9413,9899,14273,18161,21563,22535,25937,29825,34199,34685,39059,40517,42947,47321,48779,53639,61901,65303,73565,75509,78425,83771,86687,88631,96893,100295,108557,113417,114875,1171,6517,8461,10891,14293,17209,22555,26929,30331,37135,40537,44911,50257,53173,56575,59005,60949,66295,71155,75043,76501,84277,85249,87193,92539,93025,98371,100315,101287,109063,110521,114409,2159,6533,7019,15281,16739,19655,20141,21113,21599,29861,34235,34721,45899,46385,50759,59021,59507,60479,60965,63881,65339,73601,74087,78461,80891,90125,94013,95471,103247,104705,108593,117827,5575,9949,12865,13837,18697,21613,22585,24043,32791,36193,39109,44941,47857,50287,52231,59035,60979,63409,66325,72157,75073,78475,87223,88681,89653,92569,97429,98401,101317,105691,114439,114925,3149,7037,11897,16271,17729,20159,21617,25991,30851,34739,39113,42515,46403,50777,52721,55637,59525,63899,65357,65843,77507,78479,90143,90629,92087,96461,100349,103265,105209,109583,113471,116873,9499,10471,12415,13387,18247,19219,21163,22135,23593,26509,32341,35257,49837,52753,58585,61501,61987,64903,70735,73651,88231,91147,96979,99895,101353,102325,104269,105241,110101,111073,113017,113989] : List ℕ) →
  (∀ k r : ℕ, n=2*3^59*k+r ∨ n+r=2*3^59*k → 2*3^19 ≤ r) →
  2 ∈ Nat.digits 3 (2^n-1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a060318_R1_H1_R1_H3_R1.H2 := by
  intro both rest n odd _ _ cls
  have edges : ∀ i ∈ ([157,5017,5989,7933,8905,22513,23485,25429,26401,31261,32233,34177,35149,35635,38551,44383,47299,61879,64795,70627,73543,75973,78889,84721,87637,102217,105133,110965,113881,114367,115339,117283,1619,3077,6479,7937,10853,12311,16199,21059,25433,27863,32237,37097,40985,42443,45359,46817,50219,51677,55565,59939,64799,71603,72089,84725,85211,86183,86669,99305,99791,106595,111455,115829,1151,3581,5039,9413,9899,14273,18161,21563,22535,25937,29825,34199,34685,39059,40517,42947,47321,48779,53639,61901,65303,73565,75509,78425,83771,86687,88631,96893,100295,108557,113417,114875,1171,6517,8461,10891,14293,17209,22555,26929,30331,37135,40537,44911,50257,53173,56575,59005,60949,66295,71155,75043,76501,84277,85249,87193,92539,93025,98371,100315,101287,109063,110521,114409,2159,6533,7019,15281,16739,19655,20141,21113,21599,29861,34235,34721,45899,46385,50759,59021,59507,60479,60965,63881,65339,73601,74087,78461,80891,90125,94013,95471,103247,104705,108593,117827,5575,9949,12865,13837,18697,21613,22585,24043,32791,36193,39109,44941,47857,50287,52231,59035,60979,63409,66325,72157,75073,78475,87223,88681,89653,92569,97429,98401,101317,105691,114439,114925,3149,7037,11897,16271,17729,20159,21617,25991,30851,34739,39113,42515,46403,50777,52721,55637,59525,63899,65357,65843,77507,78479,90143,90629,92087,96461,100349,103265,105209,109583,113471,116873,9499,10471,12415,13387,18247,19219,21163,22135,23593,26509,32341,35257,49837,52753,58585,61501,61987,64903,70735,73651,88231,91147,96979,99895,101353,102325,104269,105241,110101,111073,113017,113989] : List ℕ), 6 < i ∧ i+6 < 118098 := by decide +kernel
  obtain ⟨low,high⟩ := edges _ cls
  by_contra miss
  apply miss
  apply rest n odd cls
  intro k r eq
  have mod : 2*3^59*k % 118098 = 0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (by decide : 118098 ∣ 2*3^59) k)
  have lo : 7 ≤ r := by
    rcases eq with e|e
    · rw [e,Nat.add_mod,mod] at low
      omega
    · rw [← e] at mod
      omega
  have ro : Odd r := by
    rw [Nat.odd_iff] at odd ⊢
    rcases eq with e|e <;> omega
  by_contra! h
  obtain ⟨⟨i,hi,pi,a⟩,⟨j,hj,pj,b⟩⟩ := both r ro lo h
  rcases eq with e|e
  · have g : 2^n ≡ 2^r [MOD 3^(i+1)] := by
      rw [e,pow_add 2 _ r]
      simpa only [one_mul] using
        ((period 59 k).of_dvd (pow_dvd_pow 3 (by omega : i+1 ≤ 59+1))).mul_right (2^r)
    exact miss (hit pi ((at_digit g).trans a))
  · exact miss (hit pj ((back e le_rfl j hj).trans b))

end OMA.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1

