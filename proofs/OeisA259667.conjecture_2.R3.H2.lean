import OMAReductions.R_OeisA259667_conjecture_2_R3
import Mathlib
/-! Multiples of the stable ternary coefficient. -/
namespace LinearDigits
def C : ℕ := 1968378766377585246718806617899

def tail (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 2 || tail (x/3) k

def tree : ℕ → ℕ → ℕ → Bool
  | 0,h,r => r == 0 || tail (C*r/(h/3)) 46
  | k+1,h,r =>
    C*r/(h/3)%3 == 2 ||
      (tree k (3*h) r && tree k (3*h) (r+h) && tree k (3*h) (r+2*h))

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



theorem correct (k d r t : ℕ) (lev : d+k=19) (ht : t < 3^k)
    (hr : 0 < r+3^d*t) (ok : tree k (3^d) r = true) :
    ∃ i < 64, C*(r+3^d*t) / 3^i % 3 = 2 := by
  induction k generalizing d r t with
  | zero =>
    have e : t = 0 := by simpa using ht
    subst t
    rw [mul_zero,add_zero] at hr ⊢
    rw [tree,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨i,hi,hit⟩ := tail_correct _ _ (ok.resolve_left hr.ne')
    rw [show 3^d/3=3^18 by rw [show d=19 by omega]; decide,
      Nat.div_div_eq_div_mul,← pow_add] at hit
    exact ⟨18+i,by omega,hit⟩
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at ok
    rcases ok with a|ok
    · cases d with
      | zero => simp at a
      | succ d =>
        rw [beq_iff_eq,pow_succ,Nat.mul_div_cancel _ (by decide : 0<3)] at a
        have eq : C*(r+3^(d+1)*t) ≡ C*r [MOD 3^(d+1)] := by
          rw [add_comm r]
          exact Nat.ModEq.modulus_mul_add.mul_left C
        exact ⟨d,by omega,(at_digit eq).trans a⟩
    rw [← pow_succ' 3 d,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    have recu (b : ℕ) (ee : t%3=b) (sub : tree k (3^(d+1)) (r+b*3^d) = true) :
        ∃ i < 64, C*(r+3^d*t) / 3^i % 3 = 2 := by
      have l : t/3 < 3^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at ht)
      have e : r+3^d*t = r+b*3^d+3^(d+1)*(t/3) := by
        have a := Nat.mod_add_div t 3
        rw [ee] at a
        rw [pow_succ 3 d]
        calc
          _ = r+3^d*(b+3*(t/3)) := by rw [a]
          _ = _ := by ring
      rw [e] at hr ⊢
      exact ih _ _ _ (by omega) l hr sub
    have rem := Nat.mod_lt t (by decide : 0 < 3)
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with u|u|u
    · exact recu 0 u (by simpa using ok.1.1)
    · exact recu 1 u (by simpa using ok.1.2)
    · exact recu 2 u ok.2

theorem merge {k h r : ℕ}
    (a : tree k (3*h) r = true)
    (b : tree k (3*h) (r+h) = true)
    (c : tree k (3*h) (r+2*h) = true) :
    tree (k+1) h r = true := by
  rw [tree,a,b,c]; simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_0 : tree 13 729 0 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_243 : tree 13 729 243 = true := by
  decide +kernel

private theorem lin_5_0 : tree 14 243 0 = true := by
  apply merge (k := 13)
  · exact lin_6_0
  · exact lin_6_243
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_324 : tree 13 729 324 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_567 : tree 13 729 567 = true := by
  decide +kernel

private theorem lin_5_81 : tree 14 243 81 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_324
  · exact lin_6_567

private theorem lin_4_0 : tree 15 81 0 = true := by
  apply merge (k := 14)
  · exact lin_5_0
  · exact lin_5_81
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_108 : tree 13 729 108 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_594 : tree 13 729 594 = true := by
  decide +kernel

private theorem lin_5_108 : tree 14 243 108 = true := by
  apply merge (k := 13)
  · exact lin_6_108
  · decide +kernel
  · exact lin_6_594

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_189 : tree 13 729 189 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_432 : tree 13 729 432 = true := by
  decide +kernel

private theorem lin_5_189 : tree 14 243 189 = true := by
  apply merge (k := 13)
  · exact lin_6_189
  · exact lin_6_432
  · decide +kernel

private theorem lin_4_27 : tree 15 81 27 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_108
  · exact lin_5_189

private theorem lin_3_0 : tree 16 27 0 = true := by
  apply merge (k := 15)
  · exact lin_4_0
  · exact lin_4_27
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_279 : tree 13 729 279 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_522 : tree 13 729 522 = true := by
  decide +kernel

private theorem lin_5_36 : tree 14 243 36 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_279
  · exact lin_6_522

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_198 : tree 13 729 198 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_684 : tree 13 729 684 = true := by
  decide +kernel

private theorem lin_5_198 : tree 14 243 198 = true := by
  apply merge (k := 13)
  · exact lin_6_198
  · decide +kernel
  · exact lin_6_684

private theorem lin_4_36 : tree 15 81 36 = true := by
  apply merge (k := 14)
  · exact lin_5_36
  · decide +kernel
  · exact lin_5_198

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_63 : tree 13 729 63 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_549 : tree 13 729 549 = true := by
  decide +kernel

private theorem lin_5_63 : tree 14 243 63 = true := by
  apply merge (k := 13)
  · exact lin_6_63
  · decide +kernel
  · exact lin_6_549

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_144 : tree 13 729 144 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_387 : tree 13 729 387 = true := by
  decide +kernel

private theorem lin_5_144 : tree 14 243 144 = true := by
  apply merge (k := 13)
  · exact lin_6_144
  · exact lin_6_387
  · decide +kernel

private theorem lin_4_63 : tree 15 81 63 = true := by
  apply merge (k := 14)
  · exact lin_5_63
  · exact lin_5_144
  · decide +kernel

private theorem lin_3_9 : tree 16 27 9 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact lin_4_36
  · exact lin_4_63

private theorem lin_2_0 : tree 17 9 0 = true := by
  apply merge (k := 16)
  · exact lin_3_0
  · exact lin_3_9
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_336 : tree 13 729 336 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_579 : tree 13 729 579 = true := by
  decide +kernel

private theorem lin_5_93 : tree 14 243 93 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_336
  · exact lin_6_579

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_174 : tree 13 729 174 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_660 : tree 13 729 660 = true := by
  decide +kernel

private theorem lin_5_174 : tree 14 243 174 = true := by
  apply merge (k := 13)
  · exact lin_6_174
  · decide +kernel
  · exact lin_6_660

private theorem lin_4_12 : tree 15 81 12 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_93
  · exact lin_5_174

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_66 : tree 13 729 66 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_309 : tree 13 729 309 = true := by
  decide +kernel

private theorem lin_5_66 : tree 14 243 66 = true := by
  apply merge (k := 13)
  · exact lin_6_66
  · exact lin_6_309
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_471 : tree 13 729 471 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_714 : tree 13 729 714 = true := by
  decide +kernel

private theorem lin_5_228 : tree 14 243 228 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_471
  · exact lin_6_714

private theorem lin_4_66 : tree 15 81 66 = true := by
  apply merge (k := 14)
  · exact lin_5_66
  · decide +kernel
  · exact lin_5_228

private theorem lin_3_12 : tree 16 27 12 = true := by
  apply merge (k := 15)
  · exact lin_4_12
  · decide +kernel
  · exact lin_4_66

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_21 : tree 13 729 21 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_264 : tree 13 729 264 = true := by
  decide +kernel

private theorem lin_5_21 : tree 14 243 21 = true := by
  apply merge (k := 13)
  · exact lin_6_21
  · exact lin_6_264
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_426 : tree 13 729 426 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_669 : tree 13 729 669 = true := by
  decide +kernel

private theorem lin_5_183 : tree 14 243 183 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_426
  · exact lin_6_669

private theorem lin_4_21 : tree 15 81 21 = true := by
  apply merge (k := 14)
  · exact lin_5_21
  · decide +kernel
  · exact lin_5_183

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_291 : tree 13 729 291 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_534 : tree 13 729 534 = true := by
  decide +kernel

private theorem lin_5_48 : tree 14 243 48 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_291
  · exact lin_6_534

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_129 : tree 13 729 129 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_615 : tree 13 729 615 = true := by
  decide +kernel

private theorem lin_5_129 : tree 14 243 129 = true := by
  apply merge (k := 13)
  · exact lin_6_129
  · decide +kernel
  · exact lin_6_615

private theorem lin_4_48 : tree 15 81 48 = true := by
  apply merge (k := 14)
  · exact lin_5_48
  · exact lin_5_129
  · decide +kernel

private theorem lin_3_21 : tree 16 27 21 = true := by
  apply merge (k := 15)
  · exact lin_4_21
  · exact lin_4_48
  · decide +kernel

private theorem lin_2_3 : tree 17 9 3 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact lin_3_12
  · exact lin_3_21

private theorem lin_1_0 : tree 18 3 0 = true := by
  apply merge (k := 17)
  · exact lin_2_0
  · exact lin_2_3
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_112 : tree 13 729 112 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_355 : tree 13 729 355 = true := by
  decide +kernel

private theorem lin_5_112 : tree 14 243 112 = true := by
  apply merge (k := 13)
  · exact lin_6_112
  · exact lin_6_355
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_436 : tree 13 729 436 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_679 : tree 13 729 679 = true := by
  decide +kernel

private theorem lin_5_193 : tree 14 243 193 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_436
  · exact lin_6_679

private theorem lin_4_31 : tree 15 81 31 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_112
  · exact lin_5_193

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_301 : tree 13 729 301 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_544 : tree 13 729 544 = true := by
  decide +kernel

private theorem lin_5_58 : tree 14 243 58 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_301
  · exact lin_6_544

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_220 : tree 13 729 220 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_706 : tree 13 729 706 = true := by
  decide +kernel

private theorem lin_5_220 : tree 14 243 220 = true := by
  apply merge (k := 13)
  · exact lin_6_220
  · decide +kernel
  · exact lin_6_706

private theorem lin_4_58 : tree 15 81 58 = true := by
  apply merge (k := 14)
  · exact lin_5_58
  · decide +kernel
  · exact lin_5_220

private theorem lin_3_4 : tree 16 27 4 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact lin_4_31
  · exact lin_4_58

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_22 : tree 13 729 22 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_265 : tree 13 729 265 = true := by
  decide +kernel

private theorem lin_5_22 : tree 14 243 22 = true := by
  apply merge (k := 13)
  · exact lin_6_22
  · exact lin_6_265
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_346 : tree 13 729 346 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_589 : tree 13 729 589 = true := by
  decide +kernel

private theorem lin_5_103 : tree 14 243 103 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_346
  · exact lin_6_589

private theorem lin_4_22 : tree 15 81 22 = true := by
  apply merge (k := 14)
  · exact lin_5_22
  · exact lin_5_103
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_157 : tree 13 729 157 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_400 : tree 13 729 400 = true := by
  decide +kernel

private theorem lin_5_157 : tree 14 243 157 = true := by
  apply merge (k := 13)
  · exact lin_6_157
  · exact lin_6_400
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_481 : tree 13 729 481 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_724 : tree 13 729 724 = true := by
  decide +kernel

private theorem lin_5_238 : tree 14 243 238 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_481
  · exact lin_6_724

private theorem lin_4_76 : tree 15 81 76 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_157
  · exact lin_5_238

private theorem lin_3_22 : tree 16 27 22 = true := by
  apply merge (k := 15)
  · exact lin_4_22
  · decide +kernel
  · exact lin_4_76

private theorem lin_2_4 : tree 17 9 4 = true := by
  apply merge (k := 16)
  · exact lin_3_4
  · decide +kernel
  · exact lin_3_22

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_7 : tree 13 729 7 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_493 : tree 13 729 493 = true := by
  decide +kernel

private theorem lin_5_7 : tree 14 243 7 = true := by
  apply merge (k := 13)
  · exact lin_6_7
  · decide +kernel
  · exact lin_6_493

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_88 : tree 13 729 88 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_331 : tree 13 729 331 = true := by
  decide +kernel

private theorem lin_5_88 : tree 14 243 88 = true := by
  apply merge (k := 13)
  · exact lin_6_88
  · exact lin_6_331
  · decide +kernel

private theorem lin_4_7 : tree 15 81 7 = true := by
  apply merge (k := 14)
  · exact lin_5_7
  · exact lin_5_88
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_142 : tree 13 729 142 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_628 : tree 13 729 628 = true := by
  decide +kernel

private theorem lin_5_142 : tree 14 243 142 = true := by
  apply merge (k := 13)
  · exact lin_6_142
  · decide +kernel
  · exact lin_6_628

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_223 : tree 13 729 223 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_466 : tree 13 729 466 = true := by
  decide +kernel

private theorem lin_5_223 : tree 14 243 223 = true := by
  apply merge (k := 13)
  · exact lin_6_223
  · exact lin_6_466
  · decide +kernel

private theorem lin_4_61 : tree 15 81 61 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_142
  · exact lin_5_223

private theorem lin_3_7 : tree 16 27 7 = true := by
  apply merge (k := 15)
  · exact lin_4_7
  · decide +kernel
  · exact lin_4_61

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_97 : tree 13 729 97 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_583 : tree 13 729 583 = true := by
  decide +kernel

private theorem lin_5_97 : tree 14 243 97 = true := by
  apply merge (k := 13)
  · exact lin_6_97
  · decide +kernel
  · exact lin_6_583

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_178 : tree 13 729 178 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_421 : tree 13 729 421 = true := by
  decide +kernel

private theorem lin_5_178 : tree 14 243 178 = true := by
  apply merge (k := 13)
  · exact lin_6_178
  · exact lin_6_421
  · decide +kernel

private theorem lin_4_16 : tree 15 81 16 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact lin_5_97
  · exact lin_5_178

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_43 : tree 13 729 43 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_286 : tree 13 729 286 = true := by
  decide +kernel

private theorem lin_5_43 : tree 14 243 43 = true := by
  apply merge (k := 13)
  · exact lin_6_43
  · exact lin_6_286
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_448 : tree 13 729 448 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem lin_6_691 : tree 13 729 691 = true := by
  decide +kernel

private theorem lin_5_205 : tree 14 243 205 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact lin_6_448
  · exact lin_6_691

private theorem lin_4_43 : tree 15 81 43 = true := by
  apply merge (k := 14)
  · exact lin_5_43
  · decide +kernel
  · exact lin_5_205

private theorem lin_3_16 : tree 16 27 16 = true := by
  apply merge (k := 15)
  · exact lin_4_16
  · exact lin_4_43
  · decide +kernel

private theorem lin_2_7 : tree 17 9 7 = true := by
  apply merge (k := 16)
  · exact lin_3_7
  · exact lin_3_16
  · decide +kernel

private theorem lin_1_1 : tree 18 3 1 = true := by
  apply merge (k := 17)
  · decide +kernel
  · exact lin_2_4
  · exact lin_2_7

private theorem lin_0_0 : tree 19 1 0 = true := by
  apply merge (k := 18)
  · exact lin_1_0
  · exact lin_1_1
  · decide +kernel

theorem result (u : ℕ) (hu : 0 < u) (ub : u < 3^19) :
    ∃ i < 64, 1968378766377585246718806617899*u / 3^i % 3 = 2 := by
  simpa only [C,pow_zero,one_mul,zero_add] using
    correct 19 0 0 u rfl ub (by simpa using hu) lin_0_0

end LinearDigits

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R3.H2 := by
  exact LinearDigits.result

