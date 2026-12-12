import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1

/-! A quadratic cutoff for the first Frobenius congruence and two
explicit exclusions. The finite check reduces the moduli by divisibility,
then evaluates the derivatives of arithmetic progression products by modular
multiplications and additions. All block transitions are checked by the kernel. -/

namespace PopovychRoots
open Polynomial Finset

noncomputable abbrev defect (p : ℕ) : Polynomial (ZMod (p^2)) := (X-1)^p-(X^p-1)

theorem weighted {p : ℕ} (hp : p.Prime) {i : ℕ} (lo : 1 ≤ i) (hi : i < p) :
    (defect p).coeff i * (i : ZMod (p^2)) = (-1)^(p-1) * (p : ZMod (p^2)) := by
  let R := ZMod (p^2)
  have form (j : ℕ) (l : 1 ≤ j) (u : j < p) :
      (defect p).coeff j = (-1:R)^(p-j) * ↑(p.choose j) := by
    unfold defect
    rw [show (X:Polynomial R) - 1 = X + C (-1:R) by simp [sub_eq_add_neg],
      coeff_sub,coeff_X_add_C_pow,coeff_sub,coeff_X_pow,coeff_one]
    simp [u.ne,show j ≠ 0 by omega]
  rw [form i lo hi]
  induction i, lo using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have lt : k < p := by omega
    have kill : (p.choose k : R) * (p:R) = 0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,sq]
      exact Nat.mul_dvd_mul (hp.dvd_choose_self (by omega) lt) (dvd_refl _)
    have recu : (p.choose (k+1) : R) * ((k+1:ℕ) : R) = -(p.choose k : R) * (k:R) := by
      rw [← Nat.cast_mul,Nat.choose_succ_right_eq,Nat.cast_mul,Nat.cast_sub lt.le,
        mul_sub,kill,zero_sub,neg_mul]
    rw [mul_assoc,recu,← ih lt,show p-k=p-(k+1)+1 by omega,pow_succ (-1:R) (p-(k+1))]
    ring

theorem collapse {p r j K : ℕ} (hr : 2 ≤ r) (hj : j < r) (hk : 0 < K)
    (last : p ≤ j+K*r)
    (dvd : (X^r-1 : Polynomial (ZMod (p^2))) ∣ defect p)
    (deg : (defect p).natDegree < p) [Nontrivial (ZMod (p^2))] :
    ∑ i ∈ range K, (defect p).coeff (j+i*r) = 0 := by
  obtain ⟨Q,hQ⟩ := dvd
  by_cases z : Q=0
  · rw [hQ,z,mul_zero]
    simp
  have eq (m : ℕ) : (∑ i ∈ range (m+1), (defect p).coeff (j+i*r)) = -Q.coeff (j+m*r) := by
    induction m with
    | zero =>
      simp only [sum_range_succ,range_zero,sum_empty,zero_add,zero_mul,add_zero]
      rw [hQ,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',if_neg (not_le_of_gt hj),zero_sub]
    | succ m ih =>
      rw [sum_range_succ,ih,hQ,sub_mul,one_mul,coeff_sub,Nat.succ_mul,← add_assoc,coeff_X_pow_mul]
      ring
  have mon : (X^r-1 : Polynomial (ZMod (p^2))).Monic := by
    simpa using (monic_X_pow_sub_C (1:ZMod (p^2)) (show r ≠ 0 by omega))
  have dn : (X^r-1 : Polynomial (ZMod (p^2))).natDegree = r := by
    simpa using (natDegree_X_pow_sub_C (R := ZMod (p^2)) (n := r) (r := 1))
  rw [hQ,mon.natDegree_mul' z,dn] at deg
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_mul] at last
  rw [eq,coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]

noncomputable def rootsPoly (p r K : ℕ) : Polynomial (ZMod p) :=
  ∏ i ∈ range K, (X + C ((i*r:ℕ) : ZMod p))

theorem vanish {p r j K : ℕ} (hp : p.Prime)
    (low : 0 < j) (top : ∀ i < K, j+i*r < p)
    (eq : ∑ i ∈ range K, (defect p).coeff (j+i*r) = 0) :
    eval (j:ZMod p) (derivative (rootsPoly p r K)) = 0 := by
  let R := ZMod (p^2)
  let a (i : ℕ) : R := ↑(j+i*r)
  let z : R := ∑ i ∈ range K, ∏ t ∈ (range K).erase i, a t
  have kill : (-1:R)^(p-1) * p * z = 0 := by
    unfold z
    rw [mul_sum]
    have h : ∀ i ∈ range K, (-1:R)^(p-1) * p * (∏ t ∈ (range K).erase i, a t) =
        (defect p).coeff (j+i*r) * ∏ t ∈ range K, a t := by
      intro i hi
      rw [← weighted hp (by omega : 1 ≤ j+i*r) (top i (mem_range.mp hi)),
        mul_assoc,← mul_prod_erase _ a hi]
    rw [sum_congr rfl h,← sum_mul,eq,zero_mul]
  have kill' : (p:R) * z = 0 := by
    rw [mul_assoc] at kill
    exact (show IsUnit ((-1:R)^(p-1)) from isUnit_one.neg.pow _).mul_right_eq_zero.mp kill
  let π := ZMod.castHom (show p ∣ p^2 from dvd_pow (dvd_refl _) (by decide)) (ZMod p)
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e : π z = 0 := by
    have d : p^2 ∣ p*z.val := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
      exact kill'
    rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← sq p]
    exact d
  unfold z a at e
  simp only [map_sum,map_prod,map_add,map_natCast,Nat.cast_add] at e
  simpa only [rootsPoly,derivative_prod_finset,derivative_add,derivative_X,derivative_C,
    add_zero,mul_one,eval_finsetSum,eval_prod,eval_add,eval_X,eval_C] using e

theorem number {p r K : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (rp : r < p)
    (lo : 0 < K) (hi : K < p)
    (dvd : (X^r-1 : Polynomial (ZMod (p^2))) ∣ defect p)
    (deg : (defect p).natDegree < p) (S : Finset ℕ)
    (bound : ∀ j ∈ S, 0 < j ∧ j < r ∧ p ≤ j+K*r ∧ ∀ i < K, j+i*r < p) :
    S.card ≤ K-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Nontrivial (ZMod (p^2)) := ZMod.nontrivial_iff.mpr (by nlinarith [hp.two_le])
  let D := rootsPoly p r K
  have ne : derivative D ≠ 0 := by
    have m : D.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)
    have d : D.natDegree = K := by
      unfold D rootsPoly
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
      simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]
    have u : D.coeff K = 1 := by
      rw [← d,coeff_natDegree,m.leadingCoeff]
    have a : (derivative D).coeff (K-1) = (K:ZMod p) := by
      rw [coeff_derivative,Nat.sub_add_cancel lo,u,one_mul,← Nat.cast_succ,Nat.succ_eq_add_one,
        Nat.sub_add_cancel lo]
    intro e
    rw [e,coeff_zero] at a
    exact (Nat.not_dvd_of_pos_of_lt lo hi) ((ZMod.natCast_eq_zero_iff _ _).mp a.symm)
  have size : (derivative D).natDegree ≤ K-1 := by
    apply (natDegree_derivative_le D).trans
    unfold D rootsPoly
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]
  by_contra! h
  have inj : Function.Injective (fun j : ↥S => (j.val : ZMod p)) := by
    intro i j e
    have eq := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt ((bound i i.property).2.1.trans rp),
      ZMod.val_natCast_of_lt ((bound j j.property).2.1.trans rp)] at eq
    exact Subtype.ext eq
  apply ne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
  · intro j
    obtain ⟨a,b,c,t⟩ := bound j j.property
    exact vanish hp a t (collapse hr b lo c dvd deg)
  · rw [Fintype.card_coe]
    exact size.trans_lt h

theorem quadratic {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (pr : 2*r < p)
    (dvd : (X^r-1 : Polynomial (ZMod (p^2))) ∣ defect p)
    (deg : (defect p).natDegree < p) :
    r ≤ 2*((p-1)/r) ∧ r^2 < 2*p := by
  let t := (p-1)/r
  let s := (p-1)%r
  have eq : t*r+s=p-1 := by unfold t s; rw [mul_comm,Nat.div_add_mod]
  have lt : s < r := Nat.mod_lt _ (by omega)
  have lo : 0 < t := Nat.div_pos (by omega) (by omega)
  have hi : t+1 < p := by
    have h := Nat.mul_le_mul_left t hr
    omega
  have a : (Icc 1 s).card ≤ (t+1)-1 := by
    apply number hp hr (by omega) (by omega) hi dvd deg
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    rw [Nat.succ_mul]
    refine ⟨l,by omega,by omega,?_⟩
    intro i le
    have := Nat.mul_le_mul_right r (Nat.le_of_lt_succ le)
    omega
  have b : (Icc (s+1) (r-1)).card ≤ t-1 := by
    apply number hp hr (by omega) lo (by omega) dvd deg
    intro j hj
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    refine ⟨by omega,by omega,by omega,?_⟩
    intro i le
    have e := Nat.mul_le_mul_right r le
    rw [Nat.succ_mul] at e
    omega
  rw [Nat.card_Icc] at a b
  have bound : r ≤ 2*t := by omega
  refine ⟨bound,?_⟩
  rw [sq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right r bound)
  rw [mul_assoc]
  omega

end PopovychRoots

namespace PopovychTable
open Polynomial Finset PopovychRoots

/- Evaluate the product and its derivative together. The input state (a,b)
is the product and derivative through the previous factors. -/
def run (p r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0,_,_,b => b
 | k+1,x,a,b => run p r k (x+r) (a*x%p) ((b*x+a)%p)

def trace (p r A B : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
 | 0,_,a,b => a == A && b == B
 | k+1,x,a,b => trace p r A B k (x+r) (a*x%p) ((b*x+a)%p)

theorem stitch {p r : ℕ} (k n A B : ℕ) {x a b : ℕ}
    (h : trace p r A B k x a b = true)
    (tail : run p r n (x+k*r) A B ≠ 0) : run p r (k+n) x a b ≠ 0 := by
  induction k generalizing x a b with
  | zero =>
    simp only [trace,Bool.and_eq_true,beq_iff_eq] at h
    simpa [h.1,h.2] using tail
  | succ k ih =>
    rw [Nat.succ_add,run]
    rw [trace] at h
    exact ih h (by rw [Nat.succ_mul] at tail; rwa [show x+r+k*r=x+(k*r+r) by omega])

def point (d : ℕ) := if d=103 then 2 else 1
def len (p d : ℕ) := (p-1-point d)/d + 1
def ok (p d : ℕ) : Bool := decide (run p d (len p d) (point d) 1 0 ≠ 0)

theorem run_lt (p r : ℕ) (hp : 0 < p) (k x a b : ℕ) (hb : b < p) :
    run p r k x a b < p := by
  induction k generalizing x a b with
  | zero => exact hb
  | succ k ih =>
    rw [run]
    exact ih _ _ _ (Nat.mod_lt _ hp)

theorem sound (p r j : ℕ) (k i a b : ℕ)
    (va : eval (j:ZMod p) (rootsPoly p r i) = a)
    (vb : eval (j:ZMod p) (derivative (rootsPoly p r i)) = b) :
    eval (j:ZMod p) (derivative (rootsPoly p r (i+k))) =
      (run p r k (j+i*r) a b : ZMod p) := by
  induction k generalizing i a b with
  | zero => exact vb
  | succ k ih =>
    rw [run,show i+(k+1)=i+1+k by omega,show j+i*r+r=j+(i+1)*r by ring]
    apply ih
    · have eq : rootsPoly p r (i+1) = rootsPoly p r i * (X+C ((i*r:ℕ):ZMod p)) :=
        Finset.prod_range_succ _ _
      simp only [eq,eval_mul,va,eval_add,eval_X,eval_C,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add]
    · have eq : rootsPoly p r (i+1) = rootsPoly p r i * (X+C ((i*r:ℕ):ZMod p)) :=
        Finset.prod_range_succ _ _
      rw [eq,derivative_mul,derivative_add,derivative_X,derivative_C,add_zero,mul_one]
      simp only [eval_add,eval_mul,va,vb,eval_X,eval_C,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]

theorem reject {p d r : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (dr : d ∣ r)
    (rr : 2 ≤ r) (big : 2*r < p)
    (dvd : (X^r-1 : Polynomial (ZMod (p^2))) ∣ defect p)
    (deg : (defect p).natDegree < p) (pass : ok p d = true) : False := by
  let : Nontrivial (ZMod (p^2)) := ZMod.nontrivial_iff.mpr (by nlinarith [hp.two_le])
  have dd : (X^d-1 : Polynomial (ZMod (p^2))) ∣ defect p := by
    refine dvd_trans ?_ dvd
    obtain ⟨k,e⟩ := dr
    rw [e,pow_mul,← geom_sum_mul ((X : Polynomial (ZMod (p^2)))^d) k]
    exact dvd_mul_left _ _
  have jlow : 0 < point d := by unfold point; split <;> omega
  have jout : point d < d := by unfold point; split <;> omega
  have dp := Nat.le_of_dvd (show 0 < r by omega) dr
  have top (i : ℕ) (h : i < len p d) : point d+i*d < p := by
    have le : i ≤ (p-1-point d)/d := Nat.le_of_lt_succ h
    have := (Nat.mul_le_mul_right d le).trans (Nat.div_mul_le_self (p-1-point d) d)
    omega
  have last : p ≤ point d+len p d*d := by
    have h := Nat.lt_mul_div_succ (p-1-point d) (by omega : 0 < d)
    rw [mul_comm d] at h
    unfold len
    omega
  have zero := vanish hp jlow top (collapse (K := len p d) hd jout (Nat.succ_pos _) last dd deg)
  have e := sound p d (point d) (len p d) 0 1 0 (by simp [rootsPoly]) (by simp [rootsPoly])
  rw [zero_add,zero_mul,add_zero,zero,eq_comm,ZMod.natCast_eq_zero_iff] at e
  have le := run_lt p d hp.pos (len p d) (point d) 1 0 hp.pos
  exact (not_le_of_gt le) (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (of_decide_eq_true pass)) e)
def tests : List ℕ := [2,5,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409]
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 18000 in
theorem cover : ∀ r ∈ Finset.Icc 2 1418, r ≠ 3 → ∃ d ∈ tests, d ∣ r := by decide +kernel
theorem limits : ∀ d ∈ tests, 2 ≤ d ∧ d ≤ 1418 := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_3001 : run 1006003 2 3001 1000001 623042 917063 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_23001 : run 1006003 2 23001 960001 359313 443976 ≠ 0 := by
  refine stitch 20000 3001 623042 917063 ?_ cert_2_3001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_43001 : run 1006003 2 43001 920001 258662 672438 ≠ 0 := by
  refine stitch 20000 23001 359313 443976 ?_ cert_2_23001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_63001 : run 1006003 2 63001 880001 746104 829764 ≠ 0 := by
  refine stitch 20000 43001 258662 672438 ?_ cert_2_43001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_83001 : run 1006003 2 83001 840001 687334 904122 ≠ 0 := by
  refine stitch 20000 63001 746104 829764 ?_ cert_2_63001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_103001 : run 1006003 2 103001 800001 220926 158942 ≠ 0 := by
  refine stitch 20000 83001 687334 904122 ?_ cert_2_83001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_123001 : run 1006003 2 123001 760001 910954 4949 ≠ 0 := by
  refine stitch 20000 103001 220926 158942 ?_ cert_2_103001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_143001 : run 1006003 2 143001 720001 178087 275194 ≠ 0 := by
  refine stitch 20000 123001 910954 4949 ?_ cert_2_123001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_163001 : run 1006003 2 163001 680001 181950 130296 ≠ 0 := by
  refine stitch 20000 143001 178087 275194 ?_ cert_2_143001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_183001 : run 1006003 2 183001 640001 209521 891946 ≠ 0 := by
  refine stitch 20000 163001 181950 130296 ?_ cert_2_163001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_203001 : run 1006003 2 203001 600001 935695 923829 ≠ 0 := by
  refine stitch 20000 183001 209521 891946 ?_ cert_2_183001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_223001 : run 1006003 2 223001 560001 432596 453539 ≠ 0 := by
  refine stitch 20000 203001 935695 923829 ?_ cert_2_203001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_243001 : run 1006003 2 243001 520001 888664 395124 ≠ 0 := by
  refine stitch 20000 223001 432596 453539 ?_ cert_2_223001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_263001 : run 1006003 2 263001 480001 917800 567998 ≠ 0 := by
  refine stitch 20000 243001 888664 395124 ?_ cert_2_243001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_283001 : run 1006003 2 283001 440001 437499 997556 ≠ 0 := by
  refine stitch 20000 263001 917800 567998 ?_ cert_2_263001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_303001 : run 1006003 2 303001 400001 616667 406380 ≠ 0 := by
  refine stitch 20000 283001 437499 997556 ?_ cert_2_283001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_323001 : run 1006003 2 323001 360001 711181 610237 ≠ 0 := by
  refine stitch 20000 303001 616667 406380 ?_ cert_2_303001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_343001 : run 1006003 2 343001 320001 959111 306874 ≠ 0 := by
  refine stitch 20000 323001 711181 610237 ?_ cert_2_323001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_363001 : run 1006003 2 363001 280001 905545 838286 ≠ 0 := by
  refine stitch 20000 343001 959111 306874 ?_ cert_2_343001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_383001 : run 1006003 2 383001 240001 743578 62441 ≠ 0 := by
  refine stitch 20000 363001 905545 838286 ?_ cert_2_363001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_403001 : run 1006003 2 403001 200001 347881 765555 ≠ 0 := by
  refine stitch 20000 383001 743578 62441 ?_ cert_2_383001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_423001 : run 1006003 2 423001 160001 785326 613994 ≠ 0 := by
  refine stitch 20000 403001 347881 765555 ?_ cert_2_403001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_443001 : run 1006003 2 443001 120001 412266 754698 ≠ 0 := by
  refine stitch 20000 423001 785326 613994 ?_ cert_2_423001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_463001 : run 1006003 2 463001 80001 238330 477011 ≠ 0 := by
  refine stitch 20000 443001 412266 754698 ?_ cert_2_443001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_483001 : run 1006003 2 483001 40001 173379 858079 ≠ 0 := by
  refine stitch 20000 463001 238330 477011 ?_ cert_2_463001
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_2_503001 : run 1006003 2 503001 1 1 0 ≠ 0 := by
  refine stitch 20000 483001 173379 858079 ?_ cert_2_483001
  decide +kernel
theorem small_2 : ok 1006003 2 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_2_503001
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_1201 : run 1006003 5 1201 1000001 499517 552363 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_21201 : run 1006003 5 21201 900001 881443 368485 ≠ 0 := by
  refine stitch 20000 1201 499517 552363 ?_ cert_5_1201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_41201 : run 1006003 5 41201 800001 169850 865771 ≠ 0 := by
  refine stitch 20000 21201 881443 368485 ?_ cert_5_21201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_61201 : run 1006003 5 61201 700001 612082 439187 ≠ 0 := by
  refine stitch 20000 41201 169850 865771 ?_ cert_5_41201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_81201 : run 1006003 5 81201 600001 518793 358826 ≠ 0 := by
  refine stitch 20000 61201 612082 439187 ?_ cert_5_61201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_101201 : run 1006003 5 101201 500001 935133 810798 ≠ 0 := by
  refine stitch 20000 81201 518793 358826 ?_ cert_5_81201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_121201 : run 1006003 5 121201 400001 692973 93495 ≠ 0 := by
  refine stitch 20000 101201 935133 810798 ?_ cert_5_101201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_141201 : run 1006003 5 141201 300001 810117 814917 ≠ 0 := by
  refine stitch 20000 121201 692973 93495 ?_ cert_5_121201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_161201 : run 1006003 5 161201 200001 281721 178159 ≠ 0 := by
  refine stitch 20000 141201 810117 814917 ?_ cert_5_141201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_181201 : run 1006003 5 181201 100001 956397 250705 ≠ 0 := by
  refine stitch 20000 161201 281721 178159 ?_ cert_5_161201
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_5_201201 : run 1006003 5 201201 1 1 0 ≠ 0 := by
  refine stitch 20000 181201 956397 250705 ?_ cert_5_181201
  decide +kernel
theorem small_5 : ok 1006003 5 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_5_201201
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_3715 : run 1006003 7 3715 980001 503506 750181 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_23715 : run 1006003 7 23715 840001 186556 149448 ≠ 0 := by
  refine stitch 20000 3715 503506 750181 ?_ cert_7_3715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_43715 : run 1006003 7 43715 700001 295598 686345 ≠ 0 := by
  refine stitch 20000 23715 186556 149448 ?_ cert_7_23715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_63715 : run 1006003 7 63715 560001 503712 327834 ≠ 0 := by
  refine stitch 20000 43715 295598 686345 ?_ cert_7_43715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_83715 : run 1006003 7 83715 420001 607012 52137 ≠ 0 := by
  refine stitch 20000 63715 503712 327834 ?_ cert_7_63715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_103715 : run 1006003 7 103715 280001 360564 658324 ≠ 0 := by
  refine stitch 20000 83715 607012 52137 ?_ cert_7_83715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_123715 : run 1006003 7 123715 140001 196351 114131 ≠ 0 := by
  refine stitch 20000 103715 360564 658324 ?_ cert_7_103715
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_7_143715 : run 1006003 7 143715 1 1 0 ≠ 0 := by
  refine stitch 20000 123715 196351 114131 ?_ cert_7_123715
  decide +kernel
theorem small_7 : ok 1006003 7 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_7_143715
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_11778 : run 1006003 9 11778 900001 733814 676007 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_31778 : run 1006003 9 31778 720001 282726 795496 ≠ 0 := by
  refine stitch 20000 11778 733814 676007 ?_ cert_9_11778
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_51778 : run 1006003 9 51778 540001 290507 622940 ≠ 0 := by
  refine stitch 20000 31778 282726 795496 ?_ cert_9_31778
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_71778 : run 1006003 9 71778 360001 734138 479608 ≠ 0 := by
  refine stitch 20000 51778 290507 622940 ?_ cert_9_51778
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_91778 : run 1006003 9 91778 180001 482354 27945 ≠ 0 := by
  refine stitch 20000 71778 734138 479608 ?_ cert_9_71778
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_9_111778 : run 1006003 9 111778 1 1 0 ≠ 0 := by
  refine stitch 20000 91778 482354 27945 ?_ cert_9_91778
  decide +kernel
theorem small_9 : ok 1006003 9 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_9_111778
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_11_11455 : run 1006003 11 11455 880001 339317 33486 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_11_31455 : run 1006003 11 31455 660001 702491 901673 ≠ 0 := by
  refine stitch 20000 11455 339317 33486 ?_ cert_11_11455
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_11_51455 : run 1006003 11 51455 440001 555047 279077 ≠ 0 := by
  refine stitch 20000 31455 702491 901673 ?_ cert_11_31455
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_11_71455 : run 1006003 11 71455 220001 589895 537634 ≠ 0 := by
  refine stitch 20000 51455 555047 279077 ?_ cert_11_51455
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_11_91455 : run 1006003 11 91455 1 1 0 ≠ 0 := by
  refine stitch 20000 71455 589895 537634 ?_ cert_11_71455
  decide +kernel
theorem small_11 : ok 1006003 11 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_11_91455
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_13_17385 : run 1006003 13 17385 780001 434006 260311 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_13_37385 : run 1006003 13 37385 520001 110080 203170 ≠ 0 := by
  refine stitch 20000 17385 434006 260311 ?_ cert_13_17385
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_13_57385 : run 1006003 13 57385 260001 822945 55121 ≠ 0 := by
  refine stitch 20000 37385 110080 203170 ?_ cert_13_37385
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_13_77385 : run 1006003 13 77385 1 1 0 ≠ 0 := by
  refine stitch 20000 57385 822945 55121 ?_ cert_13_57385
  decide +kernel
theorem small_13 : ok 1006003 13 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_13_77385
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_17_19177 : run 1006003 17 19177 680001 88233 482992 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_17_39177 : run 1006003 17 39177 340001 96779 106357 ≠ 0 := by
  refine stitch 20000 19177 88233 482992 ?_ cert_17_19177
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_17_59177 : run 1006003 17 59177 1 1 0 ≠ 0 := by
  refine stitch 20000 39177 96779 106357 ?_ cert_17_39177
  decide +kernel
theorem small_17 : ok 1006003 17 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_17_59177
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_19_12948 : run 1006003 19 12948 760001 968025 24615 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_19_32948 : run 1006003 19 32948 380001 502618 336091 ≠ 0 := by
  refine stitch 20000 12948 968025 24615 ?_ cert_19_12948
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_19_52948 : run 1006003 19 52948 1 1 0 ≠ 0 := by
  refine stitch 20000 32948 502618 336091 ?_ cert_19_32948
  decide +kernel
theorem small_19 : ok 1006003 19 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_19_52948
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_23_3740 : run 1006003 23 3740 920001 817377 500901 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_23_23740 : run 1006003 23 23740 460001 504370 541780 ≠ 0 := by
  refine stitch 20000 3740 817377 500901 ?_ cert_23_3740
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_23_43740 : run 1006003 23 43740 1 1 0 ≠ 0 := by
  refine stitch 20000 23740 504370 541780 ?_ cert_23_23740
  decide +kernel
theorem small_23 : ok 1006003 23 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_23_43740
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_29_14690 : run 1006003 29 14690 580001 638416 730096 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_29_34690 : run 1006003 29 34690 1 1 0 ≠ 0 := by
  refine stitch 20000 14690 638416 730096 ?_ cert_29_14690
  decide +kernel
theorem small_29 : ok 1006003 29 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_29_34690
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_31_12452 : run 1006003 31 12452 620001 814444 904685 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_31_32452 : run 1006003 31 32452 1 1 0 ≠ 0 := by
  refine stitch 20000 12452 814444 904685 ?_ cert_31_12452
  decide +kernel
theorem small_31 : ok 1006003 31 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_31_32452
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_37_7190 : run 1006003 37 7190 740001 35100 947690 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_37_27190 : run 1006003 37 27190 1 1 0 ≠ 0 := by
  refine stitch 20000 7190 35100 947690 ?_ cert_37_7190
  decide +kernel
theorem small_37 : ok 1006003 37 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_37_27190
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_41_4537 : run 1006003 41 4537 820001 366395 357052 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_41_24537 : run 1006003 41 24537 1 1 0 ≠ 0 := by
  refine stitch 20000 4537 366395 357052 ?_ cert_41_4537
  decide +kernel
theorem small_41 : ok 1006003 41 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_41_24537
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_43_3396 : run 1006003 43 3396 860001 984036 990244 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_43_23396 : run 1006003 43 23396 1 1 0 ≠ 0 := by
  refine stitch 20000 3396 984036 990244 ?_ cert_43_3396
  decide +kernel
theorem small_43 : ok 1006003 43 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_43_23396
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_47_1405 : run 1006003 47 1405 940001 955450 65347 ≠ 0 := by
  decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 190000 in
private theorem cert_47_21405 : run 1006003 47 21405 1 1 0 ≠ 0 := by
  refine stitch 20000 1405 955450 65347 ?_ cert_47_1405
  decide +kernel
theorem small_47 : ok 1006003 47 = true := by
  unfold ok
  apply decide_eq_true
  exact cert_47_21405
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 190000 in
theorem allTests : tests.all (ok 1006003) = true := by
  unfold tests
  rw [List.all_cons,small_2,Bool.true_and]
  rw [List.all_cons,small_5,Bool.true_and]
  rw [List.all_cons,small_7,Bool.true_and]
  rw [List.all_cons,small_9,Bool.true_and]
  rw [List.all_cons,small_11,Bool.true_and]
  rw [List.all_cons,small_13,Bool.true_and]
  rw [List.all_cons,small_17,Bool.true_and]
  rw [List.all_cons,small_19,Bool.true_and]
  rw [List.all_cons,small_23,Bool.true_and]
  rw [List.all_cons,small_29,Bool.true_and]
  rw [List.all_cons,small_31,Bool.true_and]
  rw [List.all_cons,small_37,Bool.true_and]
  rw [List.all_cons,small_41,Bool.true_and]
  rw [List.all_cons,small_43,Bool.true_and]
  rw [List.all_cons,small_47,Bool.true_and]
  decide +kernel

theorem exclusion {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (big : 2*r < p) (quadratic : r^2 < 2*p)
    (dvd : (X^r-1 : Polynomial (ZMod (p^2))) ∣ defect p)
    (deg : (defect p).natDegree < p) (which : p=11 ∨ p=1006003) : r = 3 := by
  by_contra ne
  rcases which with rfl|rfl
  · have h : r=2 ∨ r=4 := by
      have t : r < 5 := by nlinarith
      omega
    exact reject hp (d := 2) le_rfl (by rcases h with rfl|rfl <;> decide) hr big dvd deg (by decide +kernel)
  · have h : r ≤ 1418 := by nlinarith
    obtain ⟨d,hd,dv⟩ := cover r (mem_Icc.mpr ⟨hr,h⟩) ne
    exact reject hp (limits d hd).1 dv hr big dvd deg (List.all_eq_true.mp allTests d hd)
end PopovychTable
/-! A single nonzero binomial coefficient in a residue class obstructs
Frobenius lifting at precision two. -/
namespace PopovychDegree
open Polynomial

theorem choose_ne {p i : ℕ} (hp : p.Prime) (_hi : 0 < i) (lt : i < p) :
    (↑(p.choose i) : ZMod (p^2)) ≠ 0 := by
  intro h
  have div := (ZMod.natCast_eq_zero_iff _ _).mp h
  have fac : p^2 ∣ p.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial lt.le]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _
  obtain ⟨k,pk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have e : p.factorial = p * k.factorial := by rw [pk,Nat.factorial_succ]
  rw [sq,e] at fac
  have := hp.dvd_factorial.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos fac)
  omega

theorem cutoff : ∀ p r : ℕ, p.Prime → 2 ≤ r →
    let R := Polynomial (ZMod (p^2))
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ p) = Ideal.Quotient.mk I (X ^ p - 1) → 2*r < p ∧ r ≤ 2*((p-1)/r) ∧ r^2 < 2*p ∧ ((p=11 ∨ p=1006003) → r=3) := by
  intro p r hp hr
  dsimp only
  intro cong
  let R := ZMod (p^2)
  have pr := hp.two_le
  let : Nontrivial R := ZMod.nontrivial_iff.mpr (by nlinarith)
  let F : Polynomial R := (X-1)^p - (X^p-1)
  have form (i : ℕ) (hi : 0 < i) :
      F.coeff i = (-1:R)^(p-i) * ↑(p.choose i) - (if i=p then 1 else 0) := by
    unfold F
    rw [show (X:Polynomial R) - 1 = X + C (-1:R) by simp [sub_eq_add_neg],
      coeff_sub,coeff_X_add_C_pow,coeff_sub,coeff_X_pow,coeff_one]
    simp [hi.ne']
  have deg : F.natDegree < p := by
    have le : F.natDegree ≤ p := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i e
      rw [form i (by omega),Nat.choose_eq_zero_of_lt e]
      simp [e.ne']
    by_contra! h
    have nz : F ≠ 0 := by
      intro z
      rw [z,natDegree_zero] at h
      omega
    have a := (coeff_natDegree (p := F)).trans_ne (leadingCoeff_ne_zero.mpr nz)
    rw [le_antisymm le h,form _ hp.pos] at a
    simp at a
  have dvd : (X^r-1 : Polynomial R) ∣ F :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp cong)
  suffices pr' : 2*r < p by
    obtain ⟨a,b⟩ := PopovychRoots.quadratic hp hr pr' dvd deg
    exact ⟨pr',a,b,PopovychTable.exclusion hp hr pr' b dvd deg⟩
  obtain ⟨Q,hQ⟩ := dvd
  by_contra! e
  have strict : p < 2*r := by
    by_contra! g
    have dv : 2 ∣ p := ⟨r,by omega⟩
    have := (Nat.dvd_prime hp).mp dv
    omega
  let j := min (r-1) (p-1)
  have lo : 0 < j := by unfold j; omega
  have jp : j < p := by unfold j; omega
  have jr : j < r := by unfold j; omega
  have nz : F.coeff j ≠ 0 := by
    rw [form j lo,if_neg jp.ne,sub_zero]
    have unit : IsUnit ((-1:R)^(p-j)) := (isUnit_one.neg).pow _
    exact fun h => choose_ne hp lo jp (unit.mul_right_eq_zero.mp h)
  have ne : Q ≠ 0 := by
    intro z
    apply nz
    rw [hQ,z,mul_zero,coeff_zero]
  have mon : (X^r-1 : Polynomial R).Monic := by
    simpa using (monic_X_pow_sub_C (1:R) (show r ≠ 0 by omega))
  have dn : (X^r-1 : Polynomial R).natDegree = r := by
    simpa using (natDegree_X_pow_sub_C (R := R) (n := r) (r := 1))
  rw [hQ,mon.natDegree_mul' ne,dn] at deg
  have qz : Q.natDegree < j := by unfold j; omega
  apply nz
  rw [hQ,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',if_neg (not_le_of_gt jr),
    coeff_eq_zero_of_natDegree_lt qz,sub_self]
end PopovychDegree

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1_H2_R1.H2 := by
  exact PopovychDegree.cutoff

