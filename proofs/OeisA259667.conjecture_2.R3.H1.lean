import OMAReductions.R_OeisA259667_conjecture_2_R3
import Mathlib
/-! Signed residue trees for digits of positive and inverse powers of four. -/
namespace FourSides

def M : ℕ := 3^64

def tail (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 2 || tail (x/3) k

def tree (skip : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, h, r, x, _ => decide (r ≤ skip) || tail (x/h) 40
  | k+1, h, r, x, y =>
    x/h%3 == 2 ||
      (tree skip k (3*h) r x (y^3%M) &&
       tree skip k (3*h) (r+h) (x*y%M) (y^3%M) &&
       tree skip k (3*h) (r+2*h) (x*y^2%M) (y^3%M))


theorem per {B : ℕ} (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B) (d : ℕ) :
    B^(3^d) ≡ 1 [MOD 3^(d+1)] := by
  induction d with
  | zero => simpa
  | succ d ih =>
    have pp : 1 ≤ B^(3^d) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp ih.symm
    have e : B^(3^d) = 1+3^(d+1)*v := by omega
    rw [pow_succ 3 d,pow_mul B,e]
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


theorem subcase {d r x t B D : ℕ} (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B)
    (hd : d ≤ 19) (hx : x ≡ D*B^r [MOD M]) (h : x / 3^d % 3 = 2) :
    D*B^(r+3^d*t) / 3^d % 3 = 2 := by
  have g := (per p bp d).pow t
  rw [one_pow] at g
  have v : D*B^(r+3^d*t) ≡ x [MOD 3^(d+1)] := by
    rw [pow_add B r,pow_mul B,← mul_assoc]
    exact (g.mul_left (D*B^r)).trans (by
      rw [mul_one]
      exact hx.symm.of_dvd (pow_dvd_pow 3 (by omega : d+1 ≤ 64)))
  exact (at_digit v).trans h


theorem correct {B : ℕ} (D : ℕ) (skip : ℕ) (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B) (k d r x y t : ℕ) (lev : d+k=19)
    (hx : x ≡ D*B^r [MOD M]) (hy : y ≡ B^(3^d) [MOD M])
    (ht : t < 3^k) (hr : skip < r+3^d*t)
    (ok : tree skip k (3^d) r x y = true) :
    ∃ i < 59, D*B^(r+3^d*t) / 3^i % 3 = 2 := by
  induction k generalizing d r x y t with
  | zero =>
    have e : t = 0 := by simpa using ht
    subst t
    rw [mul_zero,add_zero] at hr ⊢
    rw [tree,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hi,hit⟩ := tail_correct _ _ (ok.resolve_left (hr.not_ge))
    rw [Nat.div_div_eq_div_mul,← pow_add] at hit
    have le : d+i+1 ≤ 64 := by omega
    exact ⟨d+i,by omega,(at_digit (hx.symm.of_dvd (pow_dvd_pow 3 le))).trans hit⟩
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at ok
    rcases ok with a|ok
    · exact ⟨d,by omega,subcase p bp (by omega) hx (by simpa using a)⟩
    rw [← pow_succ' 3 d,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    have step : y^3%M ≡ B^(3^(d+1)) [MOD M] := by
      rw [pow_succ 3 d,pow_mul]
      exact (Nat.mod_modEq _ _).trans (hy.pow 3)
    have recu (b z : ℕ) (p : z ≡ D*B^(r+b*3^d) [MOD M]) (ee : t%3=b)
        (sub : tree skip k (3^(d+1)) (r+b*3^d) z (y^3%M) = true) :
        ∃ i < 59, D*B^(r+3^d*t) / 3^i % 3 = 2 := by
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
      rw [one_mul,pow_add B,← mul_assoc]
      exact (Nat.mod_modEq _ _).trans (hx.mul hy)
    · apply recu 2 (x*y^2%M) _ u ok.2
      rw [pow_add B,mul_comm 2 (3^d),pow_mul B,← mul_assoc]
      exact (Nat.mod_modEq _ _).trans (hx.mul (hy.pow 2))


theorem merge {skip : ℕ} {k h r x y : ℕ}
    (a : tree skip k (3*h) r x (y^3%M) = true)
    (b : tree skip k (3*h) (r+h) (x*y%M) (y^3%M) = true)
    (c : tree skip k (3*h) (r+2*h) (x*y^2%M) (y^3%M) = true) :
    tree skip (k+1) h r x y = true := by
  rw [tree,a,b,c]; simp


set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_0 : tree 4 13 729 0 1 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_243 : tree 4 13 729 243 3433545086140249455639819855259 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_0 : tree 4 14 243 0 1 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_0
  · exact pos_6_243
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_324 : tree 4 13 729 324 2554377777313249160340497460484 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_567 : tree 4 13 729 567 3290411388473250457152562854724 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_81 : tree 4 14 243 81 1609432037109792520554512215594 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_324
  · exact pos_6_567

private theorem pos_4_0 : tree 4 15 81 0 1 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_0
  · exact pos_5_81
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_108 : tree 4 13 729 108 2970621536891078349411982683472 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_594 : tree 4 13 729 594 2294268301002991471911597110914 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_108 : tree 4 14 243 108 2970621536891078349411982683472 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_108
  · decide +kernel
  · exact pos_6_594

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_189 : tree 4 13 729 189 2060126618840818690654227511342 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_432 : tree 4 13 729 432 899965443236003688510519617305 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_189 : tree 4 14 243 189 2060126618840818690654227511342 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_189
  · exact pos_6_432
  · decide +kernel

private theorem pos_4_27 : tree 4 15 81 27 18014398509481984 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact pos_5_108
  · exact pos_5_189

private theorem pos_3_0 : tree 4 16 27 0 1 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_0
  · exact pos_4_27
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_36 : tree 4 13 729 36 4722366482869645213696 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_522 : tree 4 13 729 522 1167740755398794272173507525043 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_36 : tree 4 14 243 36 4722366482869645213696 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_36
  · decide +kernel
  · exact pos_6_522

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_198 : tree 4 13 729 198 41113801211255875311971121568 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_441 : tree 4 13 729 441 2426910821295637514817181572253 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_198 : tree 4 14 243 198 41113801211255875311971121568 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_198
  · exact pos_6_441
  · decide +kernel

private theorem pos_4_36 : tree 4 15 81 36 4722366482869645213696 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_36
  · decide +kernel
  · exact pos_5_198

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_63 : tree 4 13 729 63 339451867502037742764240332911 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_306 : tree 4 13 729 306 2242419516078541212014026441723 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_63 : tree 4 14 243 63 339451867502037742764240332911 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_63
  · exact pos_6_306
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_387 : tree 4 13 729 387 2712756030307725516013901967688 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_630 : tree 4 13 729 630 575260610434961169547340952472 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_144 : tree 4 14 243 144 2866494939144800714710572652615 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_387
  · exact pos_6_630

private theorem pos_4_63 : tree 4 15 81 63 339451867502037742764240332911 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_63
  · exact pos_5_144
  · decide +kernel

private theorem pos_3_9 : tree 4 16 27 9 262144 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact pos_4_36
  · exact pos_4_63

private theorem pos_2_0 : tree 4 17 9 0 1 262144 = true := by
  apply merge (k := 16)
  · exact pos_3_0
  · exact pos_3_9
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_12 : tree 4 13 729 12 16777216 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_498 : tree 4 13 729 498 877364439093408540254391506890 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_12 : tree 4 14 243 12 16777216 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_12
  · decide +kernel
  · exact pos_6_498

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_93 : tree 4 13 729 93 3266313846618237520836616624909 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_336 : tree 4 13 729 336 68145351700509489110453335198 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_93 : tree 4 14 243 93 3266313846618237520836616624909 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_93
  · exact pos_6_336
  · decide +kernel

private theorem pos_4_12 : tree 4 15 81 12 16777216 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_12
  · exact pos_5_93
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_120 : tree 4 13 729 120 2545942850387931925948796925211 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_363 : tree 4 13 729 363 2674107127481415036596106188653 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_120 : tree 4 14 243 120 2545942850387931925948796925211 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_120
  · exact pos_6_363
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_444 : tree 4 13 729 444 806520649757739138696411606547 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_687 : tree 4 13 729 687 2934359062299826246935267940189 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_201 : tree 4 14 243 201 2631283277520376019966151780352 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_444
  · exact pos_6_687

private theorem pos_4_39 : tree 4 15 81 39 302231454903657293676544 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact pos_5_120
  · exact pos_5_201

private theorem pos_3_12 : tree 4 16 27 12 16777216 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_12
  · exact pos_4_39
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_372 : tree 4 13 729 372 852178490469560611137745178758 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_615 : tree 4 13 729 615 3090193300736188328142733265515 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_129 : tree 4 14 243 129 1952105658667665459951528053695 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_372
  · exact pos_6_615

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_210 : tree 4 13 729 210 2982946660373409999535857470284 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_696 : tree 4 13 729 696 471554136127326093552384907753 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_210 : tree 4 14 243 210 2982946660373409999535857470284 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_210
  · decide +kernel
  · exact pos_6_696

private theorem pos_4_48 : tree 4 15 81 48 79228162514264337593543950336 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact pos_5_129
  · exact pos_5_210

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_318 : tree 4 13 729 318 1499507091909259172785296550072 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_561 : tree 4 13 729 561 1875245955459602335486353302365 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_75 : tree 4 14 243 75 823605210831141858509414628391 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_318
  · exact pos_6_561

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_237 : tree 4 13 729 237 2016953889865633001723087617084 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_723 : tree 4 13 729 723 460576514368908375380129925019 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_237 : tree 4 14 243 237 2016953889865633001723087617084 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_237
  · decide +kernel
  · exact pos_6_723

private theorem pos_4_75 : tree 4 15 81 75 823605210831141858509414628391 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_75
  · decide +kernel
  · exact pos_5_237

private theorem pos_3_21 : tree 4 16 27 21 4398046511104 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact pos_4_48
  · exact pos_4_75

private theorem pos_2_3 : tree 4 17 9 3 64 262144 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact pos_3_12
  · exact pos_3_21

private theorem pos_1_0 : tree 4 18 3 0 1 64 = true := by
  apply merge (k := 17)
  · exact pos_2_0
  · exact pos_2_3
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_1 : tree 4 13 729 1 4 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_244 : tree 4 13 729 244 3433128883683460368585732153193 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_1 : tree 4 14 243 1 4 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_1
  · exact pos_6_244
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_82 : tree 4 13 729 82 3004044328146657597560199773095 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_325 : tree 4 13 729 325 3350143468667971672046291663374 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_82 : tree 4 14 243 82 3004044328146657597560199773095 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_82
  · exact pos_6_325
  · decide +kernel

private theorem pos_4_1 : tree 4 15 81 1 4 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_1
  · exact pos_5_82
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_28 : tree 4 13 729 28 72057594037927936 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_514 : tree 4 13 729 514 1466050334417117166557059461589 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_28 : tree 4 14 243 28 72057594037927936 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_28
  · decide +kernel
  · exact pos_6_514

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_109 : tree 4 13 729 109 1581434686686775943674383466045 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_595 : tree 4 13 729 595 2309705563426940918330690265094 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_109 : tree 4 14 243 109 1581434686686775943674383466045 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_109
  · decide +kernel
  · exact pos_6_595

private theorem pos_4_28 : tree 4 15 81 28 72057594037927936 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_28
  · exact pos_5_109
  · decide +kernel

private theorem pos_3_1 : tree 4 16 27 1 4 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_1
  · exact pos_4_28
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_10 : tree 4 13 729 10 1048576 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_496 : tree 4 13 729 496 1342466710053030215512592877661 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_10 : tree 4 14 243 10 1048576 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_10
  · decide +kernel
  · exact pos_6_496

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_415 : tree 4 13 729 415 2823253526200039815548344277254 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_658 : tree 4 13 729 658 1226415618850745190415478882503 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_172 : tree 4 14 243 172 2784710472271596550947610233499 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_415
  · exact pos_6_658

private theorem pos_4_10 : tree 4 15 81 10 1048576 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_10
  · decide +kernel
  · exact pos_5_172

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_280 : tree 4 13 729 280 2117982189608440570175785938112 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_523 : tree 4 13 729 523 1237279201302664604036181010891 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_37 : tree 4 14 243 37 18889465931478580854784 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_280
  · exact pos_6_523

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_199 : tree 4 13 729 199 164455204845023501247884486272 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_442 : tree 4 13 729 442 2840275644597525089953028110450 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_199 : tree 4 14 243 199 164455204845023501247884486272 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_199
  · exact pos_6_442
  · decide +kernel

private theorem pos_4_37 : tree 4 15 81 37 18889465931478580854784 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_37
  · decide +kernel
  · exact pos_5_199

private theorem pos_3_10 : tree 4 16 27 10 1048576 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_10
  · exact pos_4_37
  · decide +kernel

private theorem pos_2_1 : tree 4 17 9 1 4 262144 = true := by
  apply merge (k := 16)
  · exact pos_3_1
  · exact pos_3_10
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_4 : tree 4 13 729 4 256 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_247 : tree 4 13 729 247 3398167877313177056042365179649 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_4 : tree 4 14 243 4 256 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_4
  · exact pos_6_247
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_166 : tree 4 13 729 166 943769289136071323679450155194 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_652 : tree 4 13 729 652 2194135003253016581430665660530 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_166 : tree 4 14 243 166 943769289136071323679450155194 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_166
  · decide +kernel
  · exact pos_6_652

private theorem pos_4_4 : tree 4 15 81 4 256 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_4
  · decide +kernel
  · exact pos_5_166

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_274 : tree 4 13 729 274 697984111492426471632203668999 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_517 : tree 4 13 729 517 1117758254797661573889880131109 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_31 : tree 4 14 243 31 4611686018427387904 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact pos_6_274
  · exact pos_6_517

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_193 : tree 4 13 729 193 2038789918495174654831332243559 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_436 : tree 4 13 729 436 334337508818607786617133048253 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_193 : tree 4 14 243 193 2038789918495174654831332243559 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_193
  · exact pos_6_436
  · decide +kernel

private theorem pos_4_31 : tree 4 15 81 31 4611686018427387904 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_31
  · decide +kernel
  · exact pos_5_193

private theorem pos_3_4 : tree 4 16 27 4 256 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_4
  · exact pos_4_31
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_13 : tree 4 13 729 13 67108864 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_499 : tree 4 13 729 499 75773936081121676359716938279 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_13 : tree 4 14 243 13 67108864 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_13
  · decide +kernel
  · exact pos_6_499

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_94 : tree 4 13 729 94 2764203925595412629372919231793 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_580 : tree 4 13 729 580 209586872604773070878486914588 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_94 : tree 4 14 243 94 2764203925595412629372919231793 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_94
  · decide +kernel
  · exact pos_6_580

private theorem pos_4_13 : tree 4 15 81 13 67108864 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_13
  · exact pos_5_94
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_40 : tree 4 13 729 40 1208925819614629174706176 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_283 : tree 4 13 729 283 1637191143532209589594185557209 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_40 : tree 4 14 243 40 1208925819614629174706176 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_40
  · exact pos_6_283
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_121 : tree 4 13 729 121 3316403760966702734479489522282 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem pos_6_364 : tree 4 13 729 364 395377049048122692410877486769 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem pos_5_121 : tree 4 14 243 121 3316403760966702734479489522282 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact pos_6_121
  · exact pos_6_364
  · decide +kernel

private theorem pos_4_40 : tree 4 15 81 40 1208925819614629174706176 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact pos_5_40
  · exact pos_5_121
  · decide +kernel

private theorem pos_3_13 : tree 4 16 27 13 67108864 18014398509481984 = true := by
  apply merge (k := 15)
  · exact pos_4_13
  · exact pos_4_40
  · decide +kernel

private theorem pos_2_4 : tree 4 17 9 4 256 262144 = true := by
  apply merge (k := 16)
  · exact pos_3_4
  · exact pos_3_13
  · decide +kernel

private theorem pos_1_1 : tree 4 18 3 1 4 64 = true := by
  apply merge (k := 17)
  · exact pos_2_1
  · exact pos_2_4
  · decide +kernel

private theorem pos_0_0 : tree 4 19 1 0 1 4 = true := by
  apply merge (k := 18)
  · exact pos_1_0
  · exact pos_1_1
  · decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_0 : tree 0 13 729 0 1 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_486 : tree 0 13 729 486 454944444952981760298796382659 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_0 : tree 0 14 243 0 1 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_0
  · decide +kernel
  · exact neg_6_486

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_162 : tree 0 13 729 162 366308714284442345198065560607 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_405 : tree 0 13 729 405 1869620902425280544557808793331 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_162 : tree 0 14 243 162 366308714284442345198065560607 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_162
  · exact neg_6_405
  · decide +kernel

private theorem neg_4_0 : tree 0 15 81 0 1 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_0
  · decide +kernel
  · exact neg_5_162

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_297 : tree 0 13 729 297 1867918527887603969119830044635 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_540 : tree 0 13 729 540 154401817782979107573874510339 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_54 : tree 0 14 243 54 1638057500295764799239737981822 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_297
  · exact neg_6_540

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_135 : tree 0 13 729 135 165613795763158498424672229112 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_621 : tree 0 13 729 621 2078695437227751112979674677175 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_135 : tree 0 14 243 135 165613795763158498424672229112 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_135
  · decide +kernel
  · exact neg_6_621

private theorem neg_4_54 : tree 0 15 81 54 1638057500295764799239737981822 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_54
  · exact neg_5_135
  · decide +kernel

private theorem neg_3_0 : tree 0 16 27 0 1 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact neg_4_0
  · decide +kernel
  · exact neg_4_54

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_99 : tree 0 13 729 99 2964512776790752877315663031772 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_342 : tree 0 13 729 342 2207596960360760479771614307075 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_99 : tree 0 14 243 99 2964512776790752877315663031772 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_99
  · exact neg_6_342
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_423 : tree 0 13 729 423 1172783075159355205008708348103 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_666 : tree 0 13 729 666 676669665653251677718306300972 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_180 : tree 0 14 243 180 1703644272062988220790234735536 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_423
  · exact neg_6_666

private theorem neg_4_18 : tree 0 15 81 18 220439747526760250225098262686 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_99
  · exact neg_5_180

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_288 : tree 0 13 729 288 3153381754312006316157843880435 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_531 : tree 0 13 729 531 2678931113430519183692422951669 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_45 : tree 0 14 243 45 747843212233738045239948532351 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_288
  · exact neg_6_531

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_207 : tree 0 13 729 207 1581607754958569381326780959970 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_693 : tree 0 13 729 693 1145077179759090810291905658001 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_207 : tree 0 14 243 207 1581607754958569381326780959970 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_207
  · decide +kernel
  · exact neg_6_693

private theorem neg_4_45 : tree 0 15 81 45 747843212233738045239948532351 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_45
  · decide +kernel
  · exact neg_5_207

private theorem neg_3_18 : tree 0 16 27 18 220439747526760250225098262686 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact neg_4_18
  · exact neg_4_45
  · decide +kernel

private theorem neg_2_0 : tree 0 17 9 0 1 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · exact neg_3_0
  · decide +kernel
  · exact neg_3_18

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_6 : tree 0 13 729 6 2789029802273727792103677714853 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_492 : tree 0 13 729 492 2841115578959052195377380214833 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_6 : tree 0 14 243 6 2789029802273727792103677714853 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_6
  · decide +kernel
  · exact neg_6_492

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_168 : tree 0 13 729 168 1476338749084325910114177322213 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_411 : tree 0 13 729 411 11354372696832993858669396229 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_168 : tree 0 14 243 168 1476338749084325910114177322213 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_168
  · exact neg_6_411
  · decide +kernel

private theorem neg_4_6 : tree 0 15 81 6 2789029802273727792103677714853 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_6
  · decide +kernel
  · exact neg_5_168

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_33 : tree 0 13 729 33 1788540761250806307231864780163 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_519 : tree 0 13 729 519 727087056134746651924611902302 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_33 : tree 0 14 243 33 1788540761250806307231864780163 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_33
  · decide +kernel
  · exact neg_6_519

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_114 : tree 0 13 729 114 2602925302355462067882490540189 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_357 : tree 0 13 729 357 2409138309830911223234509676899 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_114 : tree 0 14 243 114 2602925302355462067882490540189 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_114
  · exact neg_6_357
  · decide +kernel

private theorem neg_4_33 : tree 0 15 81 33 1788540761250806307231864780163 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_33
  · exact neg_5_114
  · decide +kernel

private theorem neg_3_6 : tree 0 16 27 6 2789029802273727792103677714853 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact neg_4_6
  · exact neg_4_33
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_42 : tree 0 13 729 42 3224075919156572594804667909811 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_285 : tree 0 13 729 285 2662770699002680123946761169542 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_42 : tree 0 14 243 42 3224075919156572594804667909811 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_42
  · exact neg_6_285
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_366 : tree 0 13 729 366 823601328685158303867549177919 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_609 : tree 0 13 729 609 1008894294981912747373898465431 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_123 : tree 0 14 243 123 1476717693867721254233967326992 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_366
  · exact neg_6_609

private theorem neg_4_42 : tree 0 15 81 42 3224075919156572594804667909811 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_42
  · exact neg_5_123
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_393 : tree 0 13 729 393 2386085005928096004028319040520 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_636 : tree 0 13 729 636 1458510139720522096648613604667 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_150 : tree 0 14 243 150 2217518453187281528471827792783 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_393
  · exact neg_6_636

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_231 : tree 0 13 729 231 3106170599548838293998070881715 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_717 : tree 0 13 729 717 2282810462879042112295852359964 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_231 : tree 0 14 243 231 3106170599548838293998070881715 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_231
  · decide +kernel
  · exact neg_6_717

private theorem neg_4_69 : tree 0 15 81 69 2076429555357273581941863976789 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_150
  · exact neg_5_231

private theorem neg_3_15 : tree 0 16 27 15 373408560542606075774892454780 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact neg_4_42
  · exact neg_4_69

private theorem neg_2_6 : tree 0 17 9 6 2789029802273727792103677714853 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · exact neg_3_6
  · exact neg_3_15
  · decide +kernel

private theorem neg_1_0 : tree 0 18 3 0 1 3380032510600441977085070197261 = true := by
  apply merge (k := 17)
  · exact neg_2_0
  · decide +kernel
  · exact neg_2_6

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_365 : tree 0 13 729 365 3294405314740633215470196711676 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_608 : tree 0 13 729 608 601893359635138504837744772443 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_122 : tree 0 14 243 122 2473186955178372532278020218687 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_365
  · exact neg_6_608

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_446 : tree 0 13 729 446 891492178208734606225190588356 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_689 : tree 0 13 729 689 1276633293463686238810675859371 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_203 : tree 0 14 243 203 3150578295169800914687582306443 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_446
  · exact neg_6_689

private theorem neg_4_41 : tree 0 15 81 41 2595252215748752925245124371401 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_122
  · exact neg_5_203

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_149 : tree 0 13 729 149 2002706172164101144571612992570 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_635 : tree 0 13 729 635 2400356738589575901936605329387 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_149 : tree 0 14 243 149 2002706172164101144571612992570 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_149
  · decide +kernel
  · exact neg_6_635

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_230 : tree 0 13 729 230 2123630937317815722018736259017 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_716 : tree 0 13 729 716 2263874210931143479867711261294 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_230 : tree 0 14 243 230 2123630937317815722018736259017 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_230
  · decide +kernel
  · exact neg_6_716

private theorem neg_4_68 : tree 0 15 81 68 1438350580844069358451757728594 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_149
  · exact neg_5_230

private theorem neg_3_14 : tree 0 16 27 14 1493634242170424303099569819120 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact neg_4_41
  · exact neg_4_68

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_293 : tree 0 13 729 293 905092118567380727235468016501 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_536 : tree 0 13 729 536 1756343329225014207675534664693 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_50 : tree 0 14 243 50 433294000029265477115334454150 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_293
  · exact neg_6_536

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_212 : tree 0 13 729 212 960561699568962050774874629389 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_455 : tree 0 13 729 455 979925710509878741214100766212 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_212 : tree 0 14 243 212 960561699568962050774874629389 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_212
  · exact neg_6_455
  · decide +kernel

private theorem neg_4_50 : tree 0 15 81 50 433294000029265477115334454150 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_50
  · decide +kernel
  · exact neg_5_212

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_77 : tree 0 13 729 77 666219577096170860534767044589 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_563 : tree 0 13 729 563 807669100218647650287235937539 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_77 : tree 0 14 243 77 666219577096170860534767044589 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_77
  · decide +kernel
  · exact neg_6_563

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_482 : tree 0 13 729 482 3154211838310418642782854014431 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_725 : tree 0 13 729 725 3150582249333072506249360310196 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_239 : tree 0 14 243 239 2700060035426843181002303088208 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_482
  · exact neg_6_725

private theorem neg_4_77 : tree 0 15 81 77 666219577096170860534767044589 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_77
  · decide +kernel
  · exact neg_5_239

private theorem neg_3_23 : tree 0 16 27 23 1187250500128004081854593433465 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact neg_4_50
  · exact neg_4_77

private theorem neg_2_5 : tree 0 17 9 5 855067748217373714441163591569 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact neg_3_14
  · exact neg_3_23

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_287 : tree 0 13 729 287 2312475556370487810657828253897 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_530 : tree 0 13 729 530 414672992844539280796144538833 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_44 : tree 0 14 243 44 2991372848934952180959794129404 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_287
  · exact neg_6_530

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_206 : tree 0 13 729 206 2892747199541765040649274750599 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_449 : tree 0 13 729 449 3233008146808741932589002124144 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_206 : tree 0 14 243 206 2892747199541765040649274750599 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_206
  · exact neg_6_449
  · decide +kernel

private theorem neg_4_44 : tree 0 15 81 44 2991372848934952180959794129404 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_44
  · decide +kernel
  · exact neg_5_206

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_71 : tree 0 13 729 71 2490434473660931932073637747430 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_314 : tree 0 13 729 314 1379965738275450157900396369747 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_71 : tree 0 14 243 71 2490434473660931932073637747430 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_71
  · exact neg_6_314
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_233 : tree 0 13 729 233 2984003766459468787159381815148 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_719 : tree 0 13 729 719 1001096609003068253182953044818 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_233 : tree 0 14 243 233 2984003766459468787159381815148 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_233
  · decide +kernel
  · exact neg_6_719

private theorem neg_4_71 : tree 0 15 81 71 2490434473660931932073637747430 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact neg_5_71
  · decide +kernel
  · exact neg_5_233

private theorem neg_3_17 : tree 0 16 27 17 881758990107041000900393050744 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact neg_4_44
  · exact neg_4_71

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_134 : tree 0 13 729 134 662455183052633993698688916448 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_620 : tree 0 13 729 620 1447414108325979482603000530138 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_134 : tree 0 14 243 134 662455183052633993698688916448 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_134
  · decide +kernel
  · exact neg_6_620

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_215 : tree 0 13 729 215 2751225570851360918255080909105 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_701 : tree 0 13 729 701 1937280339546133548142002288541 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_215 : tree 0 14 243 215 2751225570851360918255080909105 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact neg_6_215
  · decide +kernel
  · exact neg_6_701

private theorem neg_4_53 : tree 0 15 81 53 3118546180890546712301102838007 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_134
  · exact neg_5_215

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_404 : tree 0 13 729 404 611115969116097208915536994762 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_647 : tree 0 13 729 647 2703055923743902665430888616854 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_161 : tree 0 14 243 161 1465234857137769380792262242428 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_404
  · exact neg_6_647

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_485 : tree 0 13 729 485 1819777779811927041195185530636 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem neg_6_728 : tree 0 13 729 728 693043563950675348783492959087 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem neg_5_242 : tree 0 14 243 242 2617451303272928788196547802714 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact neg_6_485
  · exact neg_6_728

private theorem neg_4_80 : tree 0 15 81 80 1029784565041467313578654683452 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact neg_5_161
  · exact neg_5_242

private theorem neg_3_26 : tree 0 16 27 26 394109956908993616788430266538 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact neg_4_53
  · exact neg_4_80

private theorem neg_2_8 : tree 0 17 9 8 2534971989093210320208751106059 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact neg_3_17
  · exact neg_3_26

private theorem neg_1_2 : tree 0 18 3 2 3219078581524230454366733521201 3380032510600441977085070197261 = true := by
  apply merge (k := 17)
  · decide +kernel
  · exact neg_2_5
  · exact neg_2_8

private theorem neg_0_0 : tree 0 19 1 0 1 2575262865219384363493386816961 = true := by
  apply merge (k := 18)
  · exact neg_1_0
  · decide +kernel
  · exact neg_1_2


theorem signed (r : ℕ) (bound : r < 3^19) :
    (r ≠ 0 → r ≠ 1 → r ≠ 4 → ∃ i < 59, 4^r / 3^i % 3 = 2) ∧
    (0 < r → ∃ i < 59, 2575262865219384363493386816961^r / 3^i % 3 = 2) := by
  constructor
  · intro a b c
    by_cases sm : r ≤ 4
    · rcases (show r=2 ∨ r=3 by omega) with rfl|rfl
      · exact ⟨0+1,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
    simpa only [zero_add,pow_zero,one_mul] using
      correct (B:=4) 1 4 (by decide) (by decide) 19 0 0 1 4 r rfl
        (by decide) (by decide) bound (by simpa using not_le.mp sm) pos_0_0
  · intro hr
    simpa only [zero_add,pow_zero,one_mul] using
      correct (B:=2575262865219384363493386816961) 1 0 (by decide) (by decide) 19 0 0 1
        2575262865219384363493386816961 r rfl (by decide) (by decide) bound
        (by simpa using hr) neg_0_0

end FourSides

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R3.H1 := by
  exact FourSides.signed

