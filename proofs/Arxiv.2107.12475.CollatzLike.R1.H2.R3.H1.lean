import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

/-! A ternary tree certificate with 64 digits of modular precision.
At depth d the exponent has form r + 3^d t. The residues x and y track
4^r and 4^(3^d), respectively. A bad digit at depth d removes an entire subtree.
Surviving leaves use another forty digits. -/
namespace TernaryTree

def M : ℕ := 3^64

def tail (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 2 || tail (x/3) k

def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, h, r, x, _ => decide (r ≤ 4) || tail (x/h) 40
  | k+1, h, r, x, y =>
    x/h%3 == 2 ||
      (tree k (3*h) r x (y^3%M) &&
       tree k (3*h) (r+h) (x*y%M) (y^3%M) &&
       tree k (3*h) (r+2*h) (x*y^2%M) (y^3%M))

theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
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

theorem at_digit {x a i : ℕ} (e : x ≡ a [MOD 3^(i+1)]) :
    x / 3^i % 3 = a / 3^i % 3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_succ]
  exact congrArg (fun z => z / 3^i) (show x % 3^(i+1)=a % 3^(i+1) from e)

theorem tail_correct (x k : ℕ) (e : tail x k = true) :
    ∃ i < k, x / 3^i % 3 = 2 := by
  induction k generalizing x with
  | zero => simp [tail] at e
  | succ k ih =>
    rw [tail,Bool.or_eq_true] at e
    rcases e with h|h
    · exact ⟨0,by omega,by simpa using h⟩
    obtain ⟨i,u,v⟩ := ih _ h
    exact ⟨i+1,by omega,by rw [pow_succ',← Nat.div_div_eq_div_mul]; exact v⟩

theorem subcase {d r x t : ℕ} (hd : d ≤ 19) (hx : x ≡ 4^r [MOD M])
    (h : x / 3^d % 3 = 2) :
    4^(r+3^d*t) / 3^d % 3 = 2 := by
  have p := (per d).pow t
  rw [one_pow] at p
  have v : 4^(r+3^d*t) ≡ x [MOD 3^(d+1)] := by
    rw [pow_add 4 r,pow_mul 4]
    exact (p.mul_left (4^r)).trans (by
      rw [mul_one]
      exact hx.symm.of_dvd (pow_dvd_pow 3 (by omega : d+1 ≤ 64)))
  exact (at_digit v).trans h

theorem correct (k d r x y t : ℕ) (lev : d+k=19)
    (hx : x ≡ 4^r [MOD M]) (hy : y ≡ 4^(3^d) [MOD M])
    (ht : t < 3^k) (hr : 4 < r+3^d*t)
    (ok : tree k (3^d) r x y = true) :
    ∃ i < 59, 4^(r+3^d*t) / 3^i % 3 = 2 := by
  induction k generalizing d r x y t with
  | zero =>
    have e : t = 0 := by simpa using ht
    subst t
    rw [mul_zero,add_zero] at hr ⊢
    rw [tree,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hi,hit⟩ := tail_correct _ _ (ok.resolve_left (not_le_of_gt hr))
    rw [Nat.div_div_eq_div_mul,← pow_add] at hit
    have le : d+i+1 ≤ 64 := by omega
    exact ⟨d+i,by omega,(at_digit (hx.symm.of_dvd (pow_dvd_pow 3 le))).trans hit⟩
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at ok
    rcases ok with a|ok
    · exact ⟨d,by omega,subcase (by omega) hx (by simpa using a)⟩
    rw [← pow_succ' 3 d,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    have step : y^3%M ≡ 4^(3^(d+1)) [MOD M] := by
      rw [pow_succ 3 d,pow_mul]
      exact (Nat.mod_modEq _ _).trans (hy.pow 3)
    have recu (b z : ℕ) (p : z ≡ 4^(r+b*3^d) [MOD M]) (ee : t%3=b)
        (sub : tree k (3^(d+1)) (r+b*3^d) z (y^3%M) = true) :
        ∃ i < 59, 4^(r+3^d*t) / 3^i % 3 = 2 := by
      have l : t/3 < 3^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at ht)
      have e : r+3^d*t = r+b*3^d+3^(d+1)*(t/3) := by
        have a := Nat.mod_add_div t 3
        rw [ee] at a
        rw [pow_succ 3 d]
        calc
          _ = r+3^d*(b+3*(t/3)) := by rw [a]
          _ = _ := by ring
      rw [e] at hr ⊢
      exact ih _ _ _ _ _ (by omega) p step l hr sub
    have rem := Nat.mod_lt t (by decide : 0 < 3)
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with u|u|u
    · exact recu 0 x (by simpa using hx) u (by simpa using ok.1.1)
    · apply recu 1 (x*y%M) _ u (by simpa using ok.1.2)
      rw [one_mul,pow_add 4]
      exact (Nat.mod_modEq _ _).trans (hx.mul hy)
    · apply recu 2 (x*y^2%M) _ u ok.2
      rw [pow_add 4,mul_comm 2 (3^d),pow_mul 4]
      exact (Nat.mod_modEq _ _).trans (hx.mul (hy.pow 2))

theorem merge {k h r x y : ℕ}
    (a : tree k (3*h) r x (y^3%M) = true)
    (b : tree k (3*h) (r+h) (x*y%M) (y^3%M) = true)
    (c : tree k (3*h) (r+2*h) (x*y^2%M) (y^3%M) = true) :
    tree (k+1) h r x y = true := by
  rw [tree,a,b,c]; simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_0 : tree 13 729 0 1 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_243 : tree 13 729 243 3433545086140249455639819855259 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_0 : tree 14 243 0 1 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_0
  · exact node_6_243
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_324 : tree 13 729 324 2554377777313249160340497460484 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_567 : tree 13 729 567 3290411388473250457152562854724 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_81 : tree 14 243 81 1609432037109792520554512215594 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_324
  · exact node_6_567

private theorem node_4_0 : tree 15 81 0 1 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_0
  · exact node_5_81
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_108 : tree 13 729 108 2970621536891078349411982683472 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_594 : tree 13 729 594 2294268301002991471911597110914 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_108 : tree 14 243 108 2970621536891078349411982683472 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_108
  · decide +kernel
  · exact node_6_594

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_189 : tree 13 729 189 2060126618840818690654227511342 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_432 : tree 13 729 432 899965443236003688510519617305 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_189 : tree 14 243 189 2060126618840818690654227511342 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_189
  · exact node_6_432
  · decide +kernel

private theorem node_4_27 : tree 15 81 27 18014398509481984 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact node_5_108
  · exact node_5_189

private theorem node_3_0 : tree 16 27 0 1 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_0
  · exact node_4_27
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_36 : tree 13 729 36 4722366482869645213696 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_522 : tree 13 729 522 1167740755398794272173507525043 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_36 : tree 14 243 36 4722366482869645213696 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_36
  · decide +kernel
  · exact node_6_522

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_198 : tree 13 729 198 41113801211255875311971121568 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_441 : tree 13 729 441 2426910821295637514817181572253 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_198 : tree 14 243 198 41113801211255875311971121568 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_198
  · exact node_6_441
  · decide +kernel

private theorem node_4_36 : tree 15 81 36 4722366482869645213696 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_36
  · decide +kernel
  · exact node_5_198

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_63 : tree 13 729 63 339451867502037742764240332911 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_306 : tree 13 729 306 2242419516078541212014026441723 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_63 : tree 14 243 63 339451867502037742764240332911 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_63
  · exact node_6_306
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_387 : tree 13 729 387 2712756030307725516013901967688 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_630 : tree 13 729 630 575260610434961169547340952472 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_144 : tree 14 243 144 2866494939144800714710572652615 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_387
  · exact node_6_630

private theorem node_4_63 : tree 15 81 63 339451867502037742764240332911 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_63
  · exact node_5_144
  · decide +kernel

private theorem node_3_9 : tree 16 27 9 262144 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact node_4_36
  · exact node_4_63

private theorem node_2_0 : tree 17 9 0 1 262144 = true := by
  apply merge (k := 16)
  · exact node_3_0
  · exact node_3_9
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_12 : tree 13 729 12 16777216 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_498 : tree 13 729 498 877364439093408540254391506890 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_12 : tree 14 243 12 16777216 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_12
  · decide +kernel
  · exact node_6_498

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_93 : tree 13 729 93 3266313846618237520836616624909 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_336 : tree 13 729 336 68145351700509489110453335198 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_93 : tree 14 243 93 3266313846618237520836616624909 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_93
  · exact node_6_336
  · decide +kernel

private theorem node_4_12 : tree 15 81 12 16777216 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_12
  · exact node_5_93
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_120 : tree 13 729 120 2545942850387931925948796925211 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_363 : tree 13 729 363 2674107127481415036596106188653 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_120 : tree 14 243 120 2545942850387931925948796925211 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_120
  · exact node_6_363
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_444 : tree 13 729 444 806520649757739138696411606547 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_687 : tree 13 729 687 2934359062299826246935267940189 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_201 : tree 14 243 201 2631283277520376019966151780352 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_444
  · exact node_6_687

private theorem node_4_39 : tree 15 81 39 302231454903657293676544 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact node_5_120
  · exact node_5_201

private theorem node_3_12 : tree 16 27 12 16777216 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_12
  · exact node_4_39
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_372 : tree 13 729 372 852178490469560611137745178758 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_615 : tree 13 729 615 3090193300736188328142733265515 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_129 : tree 14 243 129 1952105658667665459951528053695 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_372
  · exact node_6_615

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_210 : tree 13 729 210 2982946660373409999535857470284 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_696 : tree 13 729 696 471554136127326093552384907753 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_210 : tree 14 243 210 2982946660373409999535857470284 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_210
  · decide +kernel
  · exact node_6_696

private theorem node_4_48 : tree 15 81 48 79228162514264337593543950336 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact node_5_129
  · exact node_5_210

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_318 : tree 13 729 318 1499507091909259172785296550072 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_561 : tree 13 729 561 1875245955459602335486353302365 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_75 : tree 14 243 75 823605210831141858509414628391 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_318
  · exact node_6_561

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_237 : tree 13 729 237 2016953889865633001723087617084 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_723 : tree 13 729 723 460576514368908375380129925019 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_237 : tree 14 243 237 2016953889865633001723087617084 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_237
  · decide +kernel
  · exact node_6_723

private theorem node_4_75 : tree 15 81 75 823605210831141858509414628391 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_75
  · decide +kernel
  · exact node_5_237

private theorem node_3_21 : tree 16 27 21 4398046511104 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact node_4_48
  · exact node_4_75

private theorem node_2_3 : tree 17 9 3 64 262144 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact node_3_12
  · exact node_3_21

private theorem node_1_0 : tree 18 3 0 1 64 = true := by
  apply merge (k := 17)
  · exact node_2_0
  · exact node_2_3
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_1 : tree 13 729 1 4 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_244 : tree 13 729 244 3433128883683460368585732153193 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_1 : tree 14 243 1 4 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_1
  · exact node_6_244
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_82 : tree 13 729 82 3004044328146657597560199773095 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_325 : tree 13 729 325 3350143468667971672046291663374 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_82 : tree 14 243 82 3004044328146657597560199773095 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_82
  · exact node_6_325
  · decide +kernel

private theorem node_4_1 : tree 15 81 1 4 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_1
  · exact node_5_82
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_28 : tree 13 729 28 72057594037927936 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_514 : tree 13 729 514 1466050334417117166557059461589 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_28 : tree 14 243 28 72057594037927936 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_28
  · decide +kernel
  · exact node_6_514

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_109 : tree 13 729 109 1581434686686775943674383466045 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_595 : tree 13 729 595 2309705563426940918330690265094 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_109 : tree 14 243 109 1581434686686775943674383466045 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_109
  · decide +kernel
  · exact node_6_595

private theorem node_4_28 : tree 15 81 28 72057594037927936 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_28
  · exact node_5_109
  · decide +kernel

private theorem node_3_1 : tree 16 27 1 4 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_1
  · exact node_4_28
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_10 : tree 13 729 10 1048576 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_496 : tree 13 729 496 1342466710053030215512592877661 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_10 : tree 14 243 10 1048576 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_10
  · decide +kernel
  · exact node_6_496

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_415 : tree 13 729 415 2823253526200039815548344277254 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_658 : tree 13 729 658 1226415618850745190415478882503 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_172 : tree 14 243 172 2784710472271596550947610233499 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_415
  · exact node_6_658

private theorem node_4_10 : tree 15 81 10 1048576 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_10
  · decide +kernel
  · exact node_5_172

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_280 : tree 13 729 280 2117982189608440570175785938112 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_523 : tree 13 729 523 1237279201302664604036181010891 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_37 : tree 14 243 37 18889465931478580854784 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_280
  · exact node_6_523

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_199 : tree 13 729 199 164455204845023501247884486272 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_442 : tree 13 729 442 2840275644597525089953028110450 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_199 : tree 14 243 199 164455204845023501247884486272 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_199
  · exact node_6_442
  · decide +kernel

private theorem node_4_37 : tree 15 81 37 18889465931478580854784 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_37
  · decide +kernel
  · exact node_5_199

private theorem node_3_10 : tree 16 27 10 1048576 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_10
  · exact node_4_37
  · decide +kernel

private theorem node_2_1 : tree 17 9 1 4 262144 = true := by
  apply merge (k := 16)
  · exact node_3_1
  · exact node_3_10
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_4 : tree 13 729 4 256 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_247 : tree 13 729 247 3398167877313177056042365179649 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_4 : tree 14 243 4 256 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_4
  · exact node_6_247
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_166 : tree 13 729 166 943769289136071323679450155194 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_652 : tree 13 729 652 2194135003253016581430665660530 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_166 : tree 14 243 166 943769289136071323679450155194 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_166
  · decide +kernel
  · exact node_6_652

private theorem node_4_4 : tree 15 81 4 256 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_4
  · decide +kernel
  · exact node_5_166

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_274 : tree 13 729 274 697984111492426471632203668999 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_517 : tree 13 729 517 1117758254797661573889880131109 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_31 : tree 14 243 31 4611686018427387904 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact node_6_274
  · exact node_6_517

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_193 : tree 13 729 193 2038789918495174654831332243559 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_436 : tree 13 729 436 334337508818607786617133048253 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_193 : tree 14 243 193 2038789918495174654831332243559 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_193
  · exact node_6_436
  · decide +kernel

private theorem node_4_31 : tree 15 81 31 4611686018427387904 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_31
  · decide +kernel
  · exact node_5_193

private theorem node_3_4 : tree 16 27 4 256 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_4
  · exact node_4_31
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_13 : tree 13 729 13 67108864 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_499 : tree 13 729 499 75773936081121676359716938279 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_13 : tree 14 243 13 67108864 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_13
  · decide +kernel
  · exact node_6_499

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_94 : tree 13 729 94 2764203925595412629372919231793 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_580 : tree 13 729 580 209586872604773070878486914588 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_94 : tree 14 243 94 2764203925595412629372919231793 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_94
  · decide +kernel
  · exact node_6_580

private theorem node_4_13 : tree 15 81 13 67108864 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_13
  · exact node_5_94
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_40 : tree 13 729 40 1208925819614629174706176 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_283 : tree 13 729 283 1637191143532209589594185557209 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_40 : tree 14 243 40 1208925819614629174706176 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_40
  · exact node_6_283
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_121 : tree 13 729 121 3316403760966702734479489522282 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem node_6_364 : tree 13 729 364 395377049048122692410877486769 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem node_5_121 : tree 14 243 121 3316403760966702734479489522282 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact node_6_121
  · exact node_6_364
  · decide +kernel

private theorem node_4_40 : tree 15 81 40 1208925819614629174706176 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact node_5_40
  · exact node_5_121
  · decide +kernel

private theorem node_3_13 : tree 16 27 13 67108864 18014398509481984 = true := by
  apply merge (k := 15)
  · exact node_4_13
  · exact node_4_40
  · decide +kernel

private theorem node_2_4 : tree 17 9 4 256 262144 = true := by
  apply merge (k := 16)
  · exact node_3_4
  · exact node_3_13
  · decide +kernel

private theorem node_1_1 : tree 18 3 1 4 64 = true := by
  apply merge (k := 17)
  · exact node_2_1
  · exact node_2_4
  · decide +kernel

private theorem node_0_0 : tree 19 1 0 1 4 = true := by
  apply merge (k := 18)
  · exact node_1_0
  · exact node_1_1
  · decide +kernel

end TernaryTree

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.H1 := by
  intro j hj lim
  simpa only [pow_zero,one_mul,zero_add] using
    TernaryTree.correct 19 0 0 1 4 j (by decide) (by decide) (by decide) lim
      (by simpa using hj) TernaryTree.node_0_0

