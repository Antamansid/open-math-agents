import OMAReductions.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1

/-! A simultaneous tree certificate for positive and negative odd exponents.
At depth d the exponent has form r+3^d*t after removing the odd unit bit.
Ignore the ternary units digit and prune as soon as a higher digit is two.
After nineteen levels, inspect forty more places in each surviving branch. -/
namespace CatalanTree

def M : ℕ := 3^64

def tail (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 2 || tail (x/3) k

def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, h, r, x, _ => decide (r ≤ 2) || tail (x/h) 41
  | k+1, h, r, x, y =>
    (decide (1 < h) && x/h%3 == 2) ||
      (tree k (3*h) r x (y^3%M) &&
       tree k (3*h) (r+h) (x*y%M) (y^3%M) &&
       tree k (3*h) (r+2*h) (x*y^2%M) (y^3%M))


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


theorem correct {B : ℕ} (D : ℕ) (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B) (k d r x y t : ℕ) (lev : d+k=19)
    (hx : x ≡ D*B^r [MOD M]) (hy : y ≡ B^(3^d) [MOD M])
    (ht : t < 3^k) (hr : 2 < r+3^d*t)
    (ok : tree k (3^d) r x y = true) :
    ∃ i < 60, 0 < i ∧ D*B^(r+3^d*t) / 3^i % 3 = 2 := by
  induction k generalizing d r x y t with
  | zero =>
    have e : t = 0 := by simpa using ht
    subst t
    rw [mul_zero,add_zero] at hr ⊢
    rw [tree,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hi,hit⟩ := tail_correct _ _ (ok.resolve_left (not_le_of_gt hr))
    rw [Nat.div_div_eq_div_mul,← pow_add] at hit
    have le : d+i+1 ≤ 64 := by omega
    exact ⟨d+i,by omega,by omega,(at_digit (hx.symm.of_dvd (pow_dvd_pow 3 le))).trans hit⟩
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at ok
    rcases ok with a|ok
    · rw [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at a
      have positive : 0 < d := by
        by_contra! h
        simp [show d=0 by omega] at a
      exact ⟨d,by omega,positive,subcase p bp (by omega) hx a.2⟩
    rw [← pow_succ' 3 d,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    have step : y^3%M ≡ B^(3^(d+1)) [MOD M] := by
      rw [pow_succ 3 d,pow_mul]
      exact (Nat.mod_modEq _ _).trans (hy.pow 3)
    have recu (b z : ℕ) (p : z ≡ D*B^(r+b*3^d) [MOD M]) (ee : t%3=b)
        (sub : tree k (3^(d+1)) (r+b*3^d) z (y^3%M) = true) :
        ∃ i < 60, 0 < i ∧ D*B^(r+3^d*t) / 3^i % 3 = 2 := by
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


theorem merge {k h r x y : ℕ}
    (a : tree k (3*h) r x (y^3%M) = true)
    (b : tree k (3*h) (r+h) (x*y%M) (y^3%M) = true)
    (c : tree k (3*h) (r+2*h) (x*y^2%M) (y^3%M) = true) :
    tree (k+1) h r x y = true := by
  rw [tree,a,b,c]; simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_0 : tree 13 729 0 2 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_486 : tree 13 729 486 1556958066460932423630543965219 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_0 : tree 14 243 0 2 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_0
  · decide +kernel
  · exact forward_6_486

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_162 : tree 13 729 162 1885169036793843322263506925038 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_648 : tree 13 729 648 392700847557407745051879319613 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_162 : tree 14 243 162 1885169036793843322263506925038 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_162
  · decide +kernel
  · exact forward_6_648

private theorem forward_4_0 : tree 15 81 0 2 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_0
  · decide +kernel
  · exact forward_5_162

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_54 : tree 13 729 54 70865281568593965978563278403 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_297 : tree 13 729 297 1790760553918848834647892793445 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_54 : tree 14 243 54 70865281568593965978563278403 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_54
  · exact forward_6_297
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_216 : tree 13 729 216 2204976577455875372490277242932 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_459 : tree 13 729 459 2079110935196569150206358344509 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_216 : tree 14 243 216 2204976577455875372490277242932 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_216
  · exact forward_6_459
  · decide +kernel

private theorem forward_4_54 : tree 15 81 54 70865281568593965978563278403 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_54
  · decide +kernel
  · exact forward_5_216

private theorem forward_3_0 : tree 16 27 0 2 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_0
  · decide +kernel
  · exact forward_4_54

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_18 : tree 13 729 18 137438953472 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_504 : tree 13 729 504 669249180974131375097080577747 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_18 : tree 14 243 18 137438953472 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_18
  · decide +kernel
  · exact forward_6_504

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_342 : tree 13 729 342 1989942243186712278262169478494 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_585 : tree 13 729 585 23437558011188576910064916099 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_99 : tree 14 243 99 2378703777344490239603287576976 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_342
  · exact forward_6_585

private theorem forward_4_18 : tree 15 81 18 137438953472 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_18
  · exact forward_5_99
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_72 : tree 13 729 72 2708303147441998561717363808138 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_315 : tree 13 729 315 905280551695292470314002789510 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_72 : tree 14 243 72 2708303147441998561717363808138 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_72
  · exact forward_6_315
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_153 : tree 13 729 153 429453441242779190694101347916 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_639 : tree 13 729 639 1182884511795057229460683554020 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_153 : tree 14 243 153 429453441242779190694101347916 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_153
  · decide +kernel
  · exact forward_6_639

private theorem forward_4_72 : tree 15 81 72 2708303147441998561717363808138 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_72
  · exact forward_5_153
  · decide +kernel

private theorem forward_3_18 : tree 16 27 18 137438953472 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_18
  · decide +kernel
  · exact forward_4_72

private theorem forward_2_0 : tree 17 9 0 2 262144 = true := by
  apply merge (k := 16)
  · exact forward_3_0
  · decide +kernel
  · exact forward_3_18

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_357 : tree 13 729 357 676976897805353489430522113852 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_600 : tree 13 729 600 2094373355585309367395466972575 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_114 : tree 14 243 114 814395798677859612785647268177 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_357
  · exact forward_6_600

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_195 : tree 13 729 195 1284806287851746103499097549 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_438 : tree 13 729 438 397748821317911717774710276253 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_195 : tree 14 243 195 1284806287851746103499097549 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_195
  · exact forward_6_438
  · decide +kernel

private theorem forward_4_33 : tree 15 81 33 147573952589676412928 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_114
  · exact forward_5_195

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_303 : tree 13 729 303 606588706798159488603227246504 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_546 : tree 13 729 546 1125534071214633479215200307526 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_60 : tree 14 243 60 1834752400389835936935864839084 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_303
  · exact forward_6_546

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_141 : tree 13 729 141 2772143451451800400973649996395 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_384 : tree 13 729 384 2660036491166500785868821253451 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_141 : tree 14 243 141 2772143451451800400973649996395 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_141
  · exact forward_6_384
  · decide +kernel

private theorem forward_4_60 : tree 15 81 60 1834752400389835936935864839084 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_60
  · exact forward_5_141
  · decide +kernel

private theorem forward_3_6 : tree 16 27 6 8192 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact forward_4_33
  · exact forward_4_60

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_132 : tree 13 729 132 2644289248400279978430456444728 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_375 : tree 13 729 375 2634648351035871201238061113313 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_132 : tree 14 243 132 2644289248400279978430456444728 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_132
  · exact forward_6_375
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_213 : tree 13 729 213 678268475327594143568507286161 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_699 : tree 13 729 699 1986304479325027735521833674607 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_213 : tree 14 243 213 678268475327594143568507286161 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_213
  · decide +kernel
  · exact forward_6_699

private theorem forward_4_51 : tree 15 81 51 3273837161240810242657927464446 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_132
  · exact forward_5_213

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_78 : tree 13 729 78 2410952377610783349469599755618 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_321 : tree 13 729 321 3084297648296987460336258498761 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_78 : tree 14 243 78 2410952377610783349469599755618 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_78
  · exact forward_6_321
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_159 : tree 13 729 159 995179340657172938220387352064 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_645 : tree 13 729 645 167089879819296018734772290429 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_159 : tree 14 243 159 995179340657172938220387352064 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_159
  · decide +kernel
  · exact forward_6_645

private theorem forward_4_78 : tree 15 81 78 2410952377610783349469599755618 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_78
  · exact forward_5_159
  · decide +kernel

private theorem forward_3_24 : tree 16 27 24 562949953421312 18014398509481984 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact forward_4_51
  · exact forward_4_78

private theorem forward_2_6 : tree 17 9 6 8192 262144 = true := by
  apply merge (k := 16)
  · exact forward_3_6
  · decide +kernel
  · exact forward_3_24

private theorem forward_1_0 : tree 18 3 0 2 64 = true := by
  apply merge (k := 17)
  · exact forward_2_0
  · decide +kernel
  · exact forward_2_6

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_2 : tree 13 729 2 32 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_488 : tree 13 729 488 875542321327331385483759818537 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_2 : tree 14 243 2 32 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_2
  · decide +kernel
  · exact forward_6_488

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_407 : tree 13 729 407 2279638094487595112031933515396 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_650 : tree 13 729 650 2849529740626011436172220024527 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_164 : tree 14 243 164 2693234026361393278953318086360 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_407
  · exact forward_6_650

private theorem forward_4_2 : tree 15 81 2 32 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_2
  · decide +kernel
  · exact forward_5_164

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_380 : tree 13 729 380 2438112531109809611363044946927 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_623 : tree 13 729 623 472872388903856084456005995320 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_137 : tree 14 243 137 2009339971386860002402317048044 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_380
  · exact forward_6_623

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_461 : tree 13 729 461 2362620580512494041381091708615 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_704 : tree 13 729 704 1234965215661010256911021943216 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_218 : tree 14 243 218 942787036368881113265944994102 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_461
  · exact forward_6_704

private theorem forward_4_56 : tree 15 81 56 1133844505097503455657012454448 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_137
  · exact forward_5_218

private theorem forward_3_2 : tree 16 27 2 32 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_2
  · decide +kernel
  · exact forward_4_56

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_254 : tree 13 729 254 232395532298407426834090444883 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_497 : tree 13 729 497 438682219546704270127195753445 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_11 : tree 14 243 11 8388608 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_254
  · exact forward_6_497

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_173 : tree 13 729 173 1675580856417697499633787332306 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_416 : tree 13 729 416 1983925287845243616439659682346 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_173 : tree 14 243 173 1675580856417697499633787332306 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_173
  · exact forward_6_416
  · decide +kernel

private theorem forward_4_11 : tree 15 81 11 8388608 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_11
  · decide +kernel
  · exact forward_5_173

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_146 : tree 13 729 146 2452058725028298269634248562374 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_389 : tree 13 729 389 966097462534404395998635733991 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_146 : tree 14 243 146 2452058725028298269634248562374 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_146
  · exact forward_6_389
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_227 : tree 13 729 227 3138212510091960254538483785432 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_470 : tree 13 729 470 2957740245883588614691082288747 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_227 : tree 14 243 227 3138212510091960254538483785432 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_227
  · exact forward_6_470
  · decide +kernel

private theorem forward_4_65 : tree 15 81 65 561408299187670314482143385309 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_146
  · exact forward_5_227

private theorem forward_3_11 : tree 16 27 11 8388608 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_11
  · decide +kernel
  · exact forward_4_65

private theorem forward_2_2 : tree 17 9 2 32 262144 = true := by
  apply merge (k := 16)
  · exact forward_3_2
  · exact forward_3_11
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_332 : tree 13 729 332 2629446560471615101449841125662 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_575 : tree 13 729 575 3246313585730821905557182511966 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_89 : tree 14 243 89 3110468384220759166066322358533 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_332
  · exact forward_6_575

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_413 : tree 13 729 413 1211327645848133098108005306977 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_656 : tree 13 729 656 582512429892907209384165996473 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_170 : tree 14 243 170 2494141196716769871779606959988 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_413
  · exact forward_6_656

private theorem forward_4_8 : tree 15 81 8 131072 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_89
  · exact forward_5_170

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_116 : tree 13 729 116 2729281317968216350596809022989 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_602 : tree 13 729 602 2606819306732337516406829757671 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_116 : tree 14 243 116 2729281317968216350596809022989 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_116
  · decide +kernel
  · exact forward_6_602

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_197 : tree 13 729 197 20556900605627937655985560784 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_683 : tree 13 729 683 961822599785451275077812391133 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_197 : tree 14 243 197 20556900605627937655985560784 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_197
  · decide +kernel
  · exact forward_6_683

private theorem forward_4_35 : tree 15 81 35 2361183241434822606848 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact forward_5_116
  · exact forward_5_197

private theorem forward_3_8 : tree 16 27 8 131072 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_8
  · exact forward_4_35
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_269 : tree 13 729 269 1671260264383453193655149661914 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_512 : tree 13 729 512 1470887724411831827566325841179 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_26 : tree 14 243 26 9007199254740992 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_269
  · exact forward_6_512

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_350 : tree 13 729 350 1543354774751700884430531690404 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_593 : tree 13 729 593 1147134150501495735955798555457 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_107 : tree 14 243 107 1485310768445539174705991341736 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact forward_6_350
  · exact forward_6_593

private theorem forward_4_26 : tree 15 81 26 9007199254740992 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_26
  · exact forward_5_107
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_80 : tree 13 729 80 804716018554896260277256107797 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_323 : tree 13 729 323 1277188888656624580170248730242 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_80 : tree 14 243 80 804716018554896260277256107797 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_80
  · exact forward_6_323
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_242 : tree 13 729 242 3433614453216380970148834472270 1428985514459351479853022862555 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem forward_6_728 : tree 13 729 728 2431334667375931982255435975918 1428985514459351479853022862555 = true := by
  decide +kernel

private theorem forward_5_242 : tree 14 243 242 3433614453216380970148834472270 3433545086140249455639819855259 = true := by
  apply merge (k := 13)
  · exact forward_6_242
  · decide +kernel
  · exact forward_6_728

private theorem forward_4_80 : tree 15 81 80 804716018554896260277256107797 1609432037109792520554512215594 = true := by
  apply merge (k := 14)
  · exact forward_5_80
  · decide +kernel
  · exact forward_5_242

private theorem forward_3_26 : tree 16 27 26 9007199254740992 18014398509481984 = true := by
  apply merge (k := 15)
  · exact forward_4_26
  · decide +kernel
  · exact forward_4_80

private theorem forward_2_8 : tree 17 9 8 131072 262144 = true := by
  apply merge (k := 16)
  · exact forward_3_8
  · decide +kernel
  · exact forward_3_26

private theorem forward_1_2 : tree 18 3 2 32 64 = true := by
  apply merge (k := 17)
  · exact forward_2_2
  · decide +kernel
  · exact forward_2_8

private theorem forward_0_0 : tree 19 1 0 2 4 = true := by
  apply merge (k := 18)
  · exact forward_1_0
  · decide +kernel
  · exact forward_1_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_0 : tree 13 729 0 1716841910146256242328924544641 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_486 : tree 13 729 486 1944314132622747122478322735970 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_0 : tree 14 243 0 1716841910146256242328924544641 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_0
  · decide +kernel
  · exact backward_6_486

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_405 : tree 13 729 405 2651652361358896514607828941306 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_648 : tree 13 729 648 1196302945541115954343323349427 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_162 : tree 14 243 162 1899996267288477414927957324944 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_405
  · exact backward_6_648

private theorem backward_4_0 : tree 15 81 0 1716841910146256242328924544641 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_0
  · decide +kernel
  · exact backward_5_162

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_135 : tree 13 729 135 82806897881579249212336114556 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_378 : tree 13 729 378 2619974599917141007759258258691 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_135 : tree 14 243 135 82806897881579249212336114556 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_135
  · exact backward_6_378
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_216 : tree 13 729 216 3348376539112368538857503066759 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_459 : tree 13 729 459 3408772082849816837787893433830 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_216 : tree 14 243 216 3348376539112368538857503066759 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_216
  · exact backward_6_459
  · decide +kernel

private theorem backward_4_54 : tree 15 81 54 819028750147882399619868990911 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact backward_5_135
  · exact backward_5_216

private theorem backward_3_0 : tree 16 27 0 1716841910146256242328924544641 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_0
  · decide +kernel
  · exact backward_4_54

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_45 : tree 13 729 45 2090763516263125264948898810816 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_531 : tree 13 729 531 3056307466861515834175136020475 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_45 : tree 14 243 45 2090763516263125264948898810816 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_45
  · decide +kernel
  · exact backward_6_531

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_126 : tree 13 729 126 3016010199739289996374320822863 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_612 : tree 13 729 612 2824575745513247840909750412812 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_126 : tree 14 243 126 3016010199739289996374320822863 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_126
  · decide +kernel
  · exact backward_6_612

private theorem backward_4_45 : tree 15 81 45 2090763516263125264948898810816 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_45
  · exact backward_5_126
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_72 : tree 13 729 72 1169725264280744612673666990749 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_315 : tree 13 729 315 2318548104967251572648705227019 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_72 : tree 14 243 72 1169725264280744612673666990749 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_72
  · exact backward_6_315
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_153 : tree 13 729 153 3048623360517509314803193553762 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_396 : tree 13 729 396 3237719870633043704398204763705 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_153 : tree 14 243 153 3048623360517509314803193553762 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_153
  · exact backward_6_396
  · decide +kernel

private theorem backward_4_72 : tree 15 81 72 1169725264280744612673666990749 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_72
  · exact backward_5_153
  · decide +kernel

private theorem backward_3_18 : tree 16 27 18 110219873763380125112549131343 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact backward_4_45
  · exact backward_4_72

private theorem backward_2_0 : tree 17 9 0 1716841910146256242328924544641 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · exact backward_3_0
  · decide +kernel
  · exact backward_3_18

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_258 : tree 13 729 258 1886695800702621310118121610838 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_501 : tree 13 729 501 1242047646680055759868817298155 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_15 : tree 14 243 15 186704280271303037887446227390 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_258
  · exact backward_6_501

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_339 : tree 13 729 339 1969426325694085659534676040780 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_582 : tree 13 729 582 1580143679472184965723401100617 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_96 : tree 14 243 96 2154945709406254988339291606117 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_339
  · exact backward_6_582

private theorem backward_4_15 : tree 15 81 15 186704280271303037887446227390 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_15
  · exact backward_5_96
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_312 : tree 13 729 312 738674445326063809229623690133 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_555 : tree 13 729 555 2299872970252485354104270189285 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_69 : tree 14 243 69 2755056687824893033299856533035 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_312
  · exact backward_6_555

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_231 : tree 13 729 231 3269927209920675389327959985498 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_474 : tree 13 729 474 3330526951172298507302757516908 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_231 : tree 14 243 231 3269927209920675389327959985498 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_231
  · exact backward_6_474
  · decide +kernel

private theorem backward_4_69 : tree 15 81 69 2755056687824893033299856533035 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_69
  · decide +kernel
  · exact backward_5_231

private theorem backward_3_15 : tree 16 27 15 186704280271303037887446227390 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_15
  · decide +kernel
  · exact backward_4_69

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_24 : tree 13 729 24 3152879655271948934307442132304 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_267 : tree 13 729 267 749999064934194116469761815169 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_24 : tree 14 243 24 3152879655271948934307442132304 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_24
  · exact backward_6_267
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_105 : tree 13 729 105 3234529891376198374572421781729 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_348 : tree 13 729 348 2145064417162737688534422046406 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_105 : tree 14 243 105 3234529891376198374572421781729 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_105
  · exact backward_6_348
  · decide +kernel

private theorem backward_4_24 : tree 15 81 24 3152879655271948934307442132304 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_24
  · exact backward_5_105
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_78 : tree 13 729 78 1370908879746713539313539289054 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_321 : tree 13 729 321 1278976165539806833661100724214 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_78 : tree 14 243 78 1370908879746713539313539289054 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_78
  · exact backward_6_321
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_240 : tree 13 729 240 337507504428355397625287886026 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_726 : tree 13 729 726 2110664691312890305610094583415 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_240 : tree 14 243 240 337507504428355397625287886026 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_240
  · decide +kernel
  · exact backward_6_726

private theorem backward_4_78 : tree 15 81 78 1370908879746713539313539289054 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_78
  · decide +kernel
  · exact backward_5_240

private theorem backward_3_24 : tree 16 27 24 3152879655271948934307442132304 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_24
  · decide +kernel
  · exact backward_4_78

private theorem backward_2_6 : tree 17 9 6 3111356811283120138380763402067 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact backward_3_15
  · exact backward_3_24

private theorem backward_1_0 : tree 18 3 0 1716841910146256242328924544641 3380032510600441977085070197261 = true := by
  apply merge (k := 17)
  · exact backward_2_0
  · decide +kernel
  · exact backward_2_6

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_83 : tree 13 729 83 1832189721444783720861815568395 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_569 : tree 13 729 569 213446378616834411906876516404 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_83 : tree 14 243 83 1832189721444783720861815568395 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_83
  · decide +kernel
  · exact backward_6_569

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_407 : tree 13 729 407 1453359705194623213909682717312 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_650 : tree 13 729 650 2864637038083986140930960094380 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_164 : tree 14 243 164 118749766705529838432997332809 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_407
  · exact backward_6_650

private theorem backward_4_2 : tree 15 81 2 3326381200908371469512291305241 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact backward_5_83
  · exact backward_5_164

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_29 : tree 13 729 29 2310085300797383338260651968318 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_515 : tree 13 729 515 357680037349734360588398084069 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_29 : tree 14 243 29 2310085300797383338260651968318 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_29
  · decide +kernel
  · exact backward_6_515

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_353 : tree 13 729 353 2771843652323025439468669697063 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_596 : tree 13 729 596 812968356129774748938136640018 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_110 : tree 14 243 110 107108133125433677147427483935 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_353
  · exact backward_6_596

private theorem backward_4_29 : tree 15 81 29 2310085300797383338260651968318 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_29
  · exact backward_5_110
  · decide +kernel

private theorem backward_3_2 : tree 16 27 2 3326381200908371469512291305241 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_2
  · exact backward_4_29
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_344 : tree 13 729 344 3180763367151363204214038684257 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_587 : tree 13 729 587 3190442828884425349487634653327 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_101 : tree 14 243 101 521851501811275087998345605903 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_344
  · exact backward_6_587

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_182 : tree 13 729 182 1770080793648224624228619380126 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_425 : tree 13 729 425 2719214955702255228795466736879 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_182 : tree 14 243 182 1770080793648224624228619380126 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_182
  · exact backward_6_425
  · decide +kernel

private theorem backward_4_20 : tree 15 81 20 221493980878493288110649888789 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact backward_5_101
  · exact backward_5_182

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_290 : tree 13 729 290 1493477231816083394272183813784 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_533 : tree 13 729 533 1264045410520254891091523841680 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_47 : tree 14 243 47 130672719766445329059306175676 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_290
  · exact backward_6_533

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_128 : tree 13 729 128 403105876251987655064510619509 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_371 : tree 13 729 371 1182407565739700419915845291563 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_128 : tree 14 243 128 403105876251987655064510619509 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_128
  · exact backward_6_371
  · decide +kernel

private theorem backward_4_47 : tree 15 81 47 130672719766445329059306175676 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_47
  · exact backward_5_128
  · decide +kernel

private theorem backward_3_20 : tree 16 27 20 221493980878493288110649888789 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_20
  · exact backward_4_47
  · decide +kernel

private theorem backward_2_2 : tree 17 9 2 3326381200908371469512291305241 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · exact backward_3_2
  · decide +kernel
  · exact backward_3_20

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_89 : tree 13 729 89 1493462664468361698949338633686 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_575 : tree 13 729 575 2531723287026856576679348419469 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_89 : tree 14 243 89 1493462664468361698949338633686 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_89
  · decide +kernel
  · exact backward_6_575

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_413 : tree 13 729 413 2897525547518583439988143587713 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_656 : tree 13 729 656 1573353389625692726406019495016 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_170 : tree 14 243 170 2943306309280692593621128210400 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_413
  · exact backward_6_656

private theorem backward_4_8 : tree 15 81 8 2984327904692861402433300097670 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact backward_5_89
  · exact backward_5_170

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_143 : tree 13 729 143 1723759162819237401191596181846 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_386 : tree 13 729 386 2280063457981402327512563752388 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_143 : tree 14 243 143 1723759162819237401191596181846 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_143
  · exact backward_6_386
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_224 : tree 13 729 224 2152443136565793117534911437070 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_710 : tree 13 729 710 941226592089992480976392600762 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_224 : tree 14 243 224 2152443136565793117534911437070 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_224
  · decide +kernel
  · exact backward_6_710

private theorem backward_4_62 : tree 15 81 62 3074955577970846757423158646695 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact backward_5_143
  · exact backward_5_224

private theorem backward_3_8 : tree 16 27 8 2984327904692861402433300097670 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_8
  · decide +kernel
  · exact backward_4_62

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_269 : tree 13 729 269 3265953523082617586646093634649 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_512 : tree 13 729 512 2289419468627924169710382844730 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_26 : tree 14 243 26 197054978454496808394215133269 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_269
  · exact backward_6_512

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_431 : tree 13 729 431 3019388342731699148555104989560 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_674 : tree 13 729 674 2305858814482212846002667199286 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_188 : tree 14 243 188 82585716597244738310717243684 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact backward_6_431
  · exact backward_6_674

private theorem backward_4_26 : tree 15 81 26 197054978454496808394215133269 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_26
  · decide +kernel
  · exact backward_5_188

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_80 : tree 13 729 80 514892282520733656789327341726 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_566 : tree 13 729 566 3359516770599864908066549782013 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_80 : tree 14 243 80 514892282520733656789327341726 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_80
  · decide +kernel
  · exact backward_6_566

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_242 : tree 13 729 242 1308725651636464394098273901357 1031681846060796958360335512092 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem backward_6_728 : tree 13 729 728 2063363692121593916720671024184 1031681846060796958360335512092 = true := by
  decide +kernel

private theorem backward_5_242 : tree 14 243 242 1308725651636464394098273901357 2371204735964488439378061495319 = true := by
  apply merge (k := 13)
  · exact backward_6_242
  · decide +kernel
  · exact backward_6_728

private theorem backward_4_80 : tree 15 81 80 514892282520733656789327341726 257446141260366828394663670863 = true := by
  apply merge (k := 14)
  · exact backward_5_80
  · decide +kernel
  · exact backward_5_242

private theorem backward_3_26 : tree 16 27 26 197054978454496808394215133269 1815369399373504646526032111275 = true := by
  apply merge (k := 15)
  · exact backward_4_26
  · decide +kernel
  · exact backward_4_80

private theorem backward_2_8 : tree 17 9 8 2984327904692861402433300097670 1492163952346430701216650048835 = true := by
  apply merge (k := 16)
  · exact backward_3_8
  · decide +kernel
  · exact backward_3_26

private theorem backward_1_2 : tree 18 3 2 3326381200908371469512291305241 3380032510600441977085070197261 = true := by
  apply merge (k := 17)
  · exact backward_2_2
  · decide +kernel
  · exact backward_2_8

private theorem backward_0_0 : tree 19 1 0 1716841910146256242328924544641 2575262865219384363493386816961 = true := by
  apply merge (k := 18)
  · exact backward_1_0
  · decide +kernel
  · exact backward_1_2

theorem signed_result
    (f : tree 19 1 0 2 4 = true)
    (b : tree 19 1 0 1716841910146256242328924544641 2575262865219384363493386816961 = true) :
    ∀ r : ℕ, Odd r → 7 ≤ r → r < 2*3^19 →
      (∃ i < 60, 0 < i ∧ 2^r / 3^i % 3 = 2) ∧
      (∃ i < 60, 0 < i ∧ ((3^64+1)/2)^r / 3^i % 3 = 2) := by
  rintro r ⟨j,rfl⟩ lo hi
  let I : ℕ := (3^64+1)/2
  rw [pow_succ' 2 (2*j),pow_succ' ((3^64+1)/2) (2*j),pow_mul 2 2,pow_mul ((3^64+1)/2) 2]
  constructor
  · simpa only [one_mul,zero_add,pow_zero] using
      correct (B:=2^2) 2 (by decide) (by decide) 19 0 0 2 4 j
        rfl (by decide) (by decide) (by omega) (by simp;omega) f
  · simpa only [one_mul,zero_add,pow_zero,I] using
      correct (B:=I^2) I (by decide) (by decide) 19 0 0 1716841910146256242328924544641 2575262865219384363493386816961 j
        rfl (by decide) (by decide) (by omega) (by simp;omega) b

end CatalanTree

theorem OMA.solution : OMA.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1.H1 := by
  exact CatalanTree.signed_result CatalanTree.forward_0_0 CatalanTree.backward_0_0

