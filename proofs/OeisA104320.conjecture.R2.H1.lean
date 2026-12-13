import OMAReductions.R_OeisA104320_conjecture_R2

/-! Signed power tree. Forward powers encode right offsets. Inverse powers
encode left offsets. The checker allows the two special negative offsets
only on the odd branch. -/
namespace SignedTree

def M : ℕ := 3^64

def tail (x : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => x % 3 == 0 || tail (x/3) k

def tree (skip : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, h, r, x, _ => (skip && decide (r ≤ 1)) || tail (x/h) 40
  | k+1, h, r, x, y =>
    x/h%3 == 0 ||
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
    ∃ i < k, x / 3^i % 3 = 0 := by
  induction k generalizing x with
  | zero => simp [tail] at e
  | succ k ih =>
    rw [tail,Bool.or_eq_true] at e
    rcases e with h|h
    · exact ⟨0,by omega,by simpa using h⟩
    obtain ⟨i,u,v⟩ := ih _ h
    exact ⟨i+1,by omega,by rw [pow_succ',← Nat.div_div_eq_div_mul]; exact v⟩


theorem subcase {d r x t B D : ℕ} (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B)
    (hd : d ≤ 17) (hx : x ≡ D*B^r [MOD M]) (h : x / 3^d % 3 = 0) :
    D*B^(r+3^d*t) / 3^d % 3 = 0 := by
  have g := (per p bp d).pow t
  rw [one_pow] at g
  have v : D*B^(r+3^d*t) ≡ x [MOD 3^(d+1)] := by
    rw [pow_add B r,pow_mul B,← mul_assoc]
    exact (g.mul_left (D*B^r)).trans (by
      rw [mul_one]
      exact hx.symm.of_dvd (pow_dvd_pow 3 (by omega : d+1 ≤ 64)))
  exact (at_digit v).trans h


theorem correct {B : ℕ} (D : ℕ) (skip : Bool) (p : B ≡ 1 [MOD 3]) (bp : 1 ≤ B) (k d r x y t : ℕ) (lev : d+k=17)
    (hx : x ≡ D*B^r [MOD M]) (hy : y ≡ B^(3^d) [MOD M])
    (ht : t < 3^k) (hr : skip = true → 1 < r+3^d*t)
    (ok : tree skip k (3^d) r x y = true) :
    ∃ i < 57, D*B^(r+3^d*t) / 3^i % 3 = 0 := by
  induction k generalizing d r x y t with
  | zero =>
    have e : t = 0 := by simpa using ht
    subst t
    rw [mul_zero,add_zero] at hr ⊢
    rw [tree,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨i,hi,hit⟩ := tail_correct _ _ (ok.resolve_left (fun g => (hr g.1).not_ge g.2))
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
        ∃ i < 57, D*B^(r+3^d*t) / 3^i % 3 = 0 := by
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


theorem merge {skip : Bool} {k h r x y : ℕ}
    (a : tree skip k (3*h) r x (y^3%M) = true)
    (b : tree skip k (3*h) (r+h) (x*y%M) (y^3%M) = true)
    (c : tree skip k (3*h) (r+2*h) (x*y^2%M) (y^3%M) = true) :
    tree skip (k+1) h r x y = true := by
  rw [tree,a,b,c]; simp


set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_40 : tree false 13 81 40 1208925819614629174706176 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_67 : tree false 13 81 67 1057582573208850031199297993191 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_13 : tree false 14 27 13 67108864 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact even_4_40
  · exact even_4_67

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_49 : tree false 13 81 49 316912650057057350374175801344 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_76 : tree false 13 81 76 3294420843324567434037658513564 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_22 : tree false 14 27 22 17592186044416 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact even_4_49
  · exact even_4_76

private theorem even_2_4 : tree false 15 9 4 256 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact even_3_13
  · exact even_3_22

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_16 : tree false 13 81 16 4294967296 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_43 : tree false 13 81 43 77371252455336267181195264 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_16 : tree false 14 27 16 4294967296 18014398509481984 = true := by
  apply merge (k := 13)
  · exact even_4_16
  · exact even_4_43
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_25 : tree false 13 81 25 1125899906842624 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_52 : tree false 13 81 52 3113990502189108000658005839611 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_25 : tree false 14 27 25 1125899906842624 18014398509481984 = true := by
  apply merge (k := 13)
  · exact even_4_25
  · exact even_4_52
  · decide +kernel

private theorem even_2_7 : tree false 15 9 7 16384 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact even_3_16
  · exact even_3_25

private theorem even_1_1 : tree false 16 3 1 4 64 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact even_2_4
  · exact even_2_7

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_11 : tree false 13 81 11 4194304 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_38 : tree false 13 81 38 75557863725914323419136 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_11 : tree false 14 27 11 4194304 18014398509481984 = true := by
  apply merge (k := 13)
  · exact even_4_11
  · exact even_4_38
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_20 : tree false 13 81 20 1099511627776 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_74 : tree false 13 81 74 1064322257780913585791815929418 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_20 : tree false 14 27 20 1099511627776 18014398509481984 = true := by
  apply merge (k := 13)
  · exact even_4_20
  · decide +kernel
  · exact even_4_74

private theorem even_2_2 : tree false 15 9 2 16 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact even_3_11
  · exact even_3_20

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_32 : tree false 13 81 32 18446744073709551616 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_59 : tree false 13 81 59 1946185960194985734445907649526 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_5 : tree false 14 27 5 1024 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact even_4_32
  · exact even_4_59

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_14 : tree false 13 81 14 268435456 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem even_4_41 : tree false 13 81 41 4835703278458516698824704 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem even_3_14 : tree false 14 27 14 268435456 18014398509481984 = true := by
  apply merge (k := 13)
  · exact even_4_14
  · exact even_4_41
  · decide +kernel

private theorem even_2_5 : tree false 15 9 5 1024 262144 = true := by
  apply merge (k := 14)
  · exact even_3_5
  · exact even_3_14
  · decide +kernel

private theorem even_1_2 : tree false 16 3 2 16 64 = true := by
  apply merge (k := 15)
  · exact even_2_2
  · exact even_2_5
  · decide +kernel

private theorem even_0_0 : tree false 17 1 0 1 4 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact even_1_1
  · exact even_1_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_40 : tree false 13 81 40 2417851639229258349412352 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_67 : tree false 13 81 67 2115165146417700062398595986382 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_13 : tree false 14 27 13 134217728 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_40
  · exact odd_4_67

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_22 : tree false 13 81 22 35184372088832 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_76 : tree false 13 81 76 3155157866356622383417467937847 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_22 : tree false 14 27 22 35184372088832 18014398509481984 = true := by
  apply merge (k := 13)
  · exact odd_4_22
  · decide +kernel
  · exact odd_4_76

private theorem odd_2_4 : tree false 15 9 4 512 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact odd_3_13
  · exact odd_3_22

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_7 : tree false 13 81 7 32768 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_34 : tree false 13 81 34 590295810358705651712 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_7 : tree false 14 27 7 32768 18014398509481984 = true := by
  apply merge (k := 13)
  · exact odd_4_7
  · exact odd_4_34
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_52 : tree false 13 81 52 2794297184085703516658162589941 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_79 : tree false 13 81 79 2776441869858108428562700843910 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_25 : tree false 14 27 25 2251799813685248 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_52
  · exact odd_4_79

private theorem odd_2_7 : tree false 15 9 7 32768 262144 = true := by
  apply merge (k := 14)
  · exact odd_3_7
  · decide +kernel
  · exact odd_3_25

private theorem odd_1_1 : tree false 16 3 1 8 64 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact odd_2_4
  · exact odd_2_7

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_41 : tree false 13 81 41 9671406556917033397649408 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_68 : tree false 13 81 68 1593292945085775280278685766966 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_14 : tree false 14 27 14 536870912 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_41
  · exact odd_4_68

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_50 : tree false 13 81 50 2535301200456458802993406410752 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_77 : tree false 13 81 77 2319580004548952079696324483545 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_23 : tree false 14 27 23 140737488355328 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_50
  · exact odd_4_77

private theorem odd_2_5 : tree false 15 9 5 2048 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact odd_3_14
  · exact odd_3_23

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_44 : tree false 13 81 44 618970019642690137449562112 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_71 : tree false 13 81 71 2393917697006755882758265496675 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_17 : tree false 14 27 17 34359738368 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_44
  · exact odd_4_71

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_53 : tree false 13 81 53 876137275465276612659103091921 1609432037109792520554512215594 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_4_80 : tree false 13 81 80 804716018554896260277256107797 1609432037109792520554512215594 = true := by
  decide +kernel

private theorem odd_3_26 : tree false 14 27 26 9007199254740992 18014398509481984 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact odd_4_53
  · exact odd_4_80

private theorem odd_2_8 : tree false 15 9 8 131072 262144 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact odd_3_17
  · exact odd_3_26

private theorem odd_1_2 : tree false 16 3 2 32 64 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact odd_2_5
  · exact odd_2_8

private theorem odd_0_0 : tree false 17 1 0 2 4 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact odd_1_1
  · exact odd_1_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_40 : tree false 13 81 40 79957402117474247006950217761 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_67 : tree false 13 81 67 2319718503083764949149181825095 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_13 : tree false 14 27 13 2540853148389184727740430187199 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact invEven_4_40
  · exact invEven_4_67

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_22 : tree false 13 81 22 1315318180219503842760524644579 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_49 : tree false 13 81 49 1733176000117061908461337816600 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_22 : tree false 14 27 22 1315318180219503842760524644579 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invEven_4_22
  · exact invEven_4_49
  · decide +kernel

private theorem invEven_2_4 : tree false 15 9 4 3420270992869494857764654366276 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · decide +kernel
  · exact invEven_3_13
  · exact invEven_3_22

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_7 : tree false 13 81 7 3272520315787816311519306245674 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_61 : tree false 13 81 61 563857881719186666780325548593 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_7 : tree false 14 27 7 3272520315787816311519306245674 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invEven_4_7
  · decide +kernel
  · exact invEven_4_61

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_43 : tree false 13 81 43 1664439934862271269865629249773 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_70 : tree false 13 81 70 3094370254058702758978852811158 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_16 : tree false 14 27 16 93352140135651518943723113695 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact invEven_4_43
  · exact invEven_4_70

private theorem invEven_2_7 : tree false 15 9 7 3272520315787816311519306245674 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invEven_3_7
  · exact invEven_3_16
  · decide +kernel

private theorem invEven_1_1 : tree false 16 3 1 2575262865219384363493386816961 3380032510600441977085070197261 = true := by
  apply merge (k := 15)
  · decide +kernel
  · exact invEven_2_4
  · exact invEven_2_7

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_29 : tree false 13 81 29 1186486781302254191863454847355 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_56 : tree false 13 81 56 531589071305049360534714760024 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_2 : tree false 14 27 2 3219078581524230454366733521201 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact invEven_4_29
  · exact invEven_4_56

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_38 : tree false 13 81 38 1279318433879587952111203484176 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_65 : tree false 13 81 65 2778657846415114339808418308710 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_11 : tree false 14 27 11 2883128351009318312610543013093 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact invEven_4_38
  · exact invEven_4_65

private theorem invEven_2_2 : tree false 15 9 2 3219078581524230454366733521201 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invEven_3_2
  · exact invEven_3_11
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_5 : tree false 13 81 5 855067748217373714441163591569 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_32 : tree false 13 81 32 286795404418200259611760942090 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_5 : tree false 14 27 5 855067748217373714441163591569 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invEven_4_5
  · exact invEven_4_32
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_14 : tree false 13 81 14 1493634242170424303099569819120 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invEven_4_41 : tree false 13 81 41 2595252215748752925245124371401 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invEven_3_14 : tree false 14 27 14 1493634242170424303099569819120 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invEven_4_14
  · exact invEven_4_41
  · decide +kernel

private theorem invEven_2_5 : tree false 15 9 5 855067748217373714441163591569 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invEven_3_5
  · exact invEven_3_14
  · decide +kernel

private theorem invEven_1_2 : tree false 16 3 2 3219078581524230454366733521201 3380032510600441977085070197261 = true := by
  apply merge (k := 15)
  · exact invEven_2_2
  · exact invEven_2_5
  · decide +kernel

private theorem invEven_0_0 : tree false 17 1 0 1 2575262865219384363493386816961 = true := by
  apply merge (k := 16)
  · decide +kernel
  · exact invEven_1_1
  · exact invEven_1_2

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_0 : tree true 13 81 0 1716841910146256242328924544641 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_27 : tree true 13 81 27 2624526609833008565591940600278 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_0 : tree true 14 27 0 1716841910146256242328924544641 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_0
  · exact invOdd_4_27
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_9 : tree true 13 81 9 2462923886319471592937249569058 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_36 : tree true 13 81 36 3367179830451678647573929694846 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_9 : tree true 14 27 9 2462923886319471592937249569058 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_9
  · exact invOdd_4_36
  · decide +kernel

private theorem invOdd_2_0 : tree true 15 9 0 1716841910146256242328924544641 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invOdd_3_0
  · exact invOdd_3_9
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_3 : tree true 13 81 3 3406858165446477230871459643271 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_30 : tree true 13 81 30 2294363235345602076894087536720 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_3 : tree true 14 27 3 3406858165446477230871459643271 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_3
  · exact invOdd_4_30
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_12 : tree true 13 81 12 1648022476485856970823011285117 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_39 : tree true 13 81 39 159914804234948494013900435522 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_12 : tree true 14 27 12 1648022476485856970823011285117 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_12
  · exact invOdd_4_39
  · decide +kernel

private theorem invOdd_2_3 : tree true 15 9 3 3406858165446477230871459643271 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invOdd_3_3
  · exact invOdd_3_12
  · decide +kernel

private theorem invOdd_1_0 : tree true 16 3 0 1716841910146256242328924544641 3380032510600441977085070197261 = true := by
  apply merge (k := 15)
  · exact invOdd_2_0
  · exact invOdd_2_3
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_1 : tree true 13 81 1 3004473342755948424075617953121 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_28 : tree true 13 81 28 2372973562604508383726909694710 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_1 : tree true 14 27 1 3004473342755948424075617953121 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_1
  · exact invOdd_4_28
  · decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_46 : tree true 13 81 46 522690879065781316237224702704 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_73 : tree true 13 81 73 2867694181289570516661803564648 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_19 : tree true 14 27 19 885975923513973152442599555156 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · decide +kernel
  · exact invOdd_4_46
  · exact invOdd_4_73

private theorem invOdd_2_1 : tree true 15 9 1 3004473342755948424075617953121 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invOdd_3_1
  · decide +kernel
  · exact invOdd_3_19

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_4 : tree true 13 81 4 1710135496434747428882327183138 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_58 : tree true 13 81 58 875033113551410913681172108571 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_4 : tree true 14 27 4 1710135496434747428882327183138 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_4
  · decide +kernel
  · exact invOdd_4_58

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_13 : tree true 13 81 13 2987268484340848606199139638240 257446141260366828394663670863 = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem invOdd_4_40 : tree true 13 81 40 1756820611204993365832399653521 257446141260366828394663670863 = true := by
  decide +kernel

private theorem invOdd_3_13 : tree true 14 27 13 2987268484340848606199139638240 1815369399373504646526032111275 = true := by
  apply merge (k := 13)
  · exact invOdd_4_13
  · exact invOdd_4_40
  · decide +kernel

private theorem invOdd_2_4 : tree true 15 9 4 1710135496434747428882327183138 1492163952346430701216650048835 = true := by
  apply merge (k := 14)
  · exact invOdd_3_4
  · exact invOdd_3_13
  · decide +kernel

private theorem invOdd_1_1 : tree true 16 3 1 3004473342755948424075617953121 3380032510600441977085070197261 = true := by
  apply merge (k := 15)
  · exact invOdd_2_1
  · exact invOdd_2_4
  · decide +kernel

private theorem invOdd_0_0 : tree true 17 1 0 1716841910146256242328924544641 2575262865219384363493386816961 = true := by
  apply merge (k := 16)
  · exact invOdd_1_0
  · exact invOdd_1_1
  · decide +kernel


theorem signed_result
(even_0_0 : tree false 17 1 0 1 4 = true)
(odd_0_0 : tree false 17 1 0 2 4 = true)
(invEven_0_0 : tree false 17 1 0 1 2575262865219384363493386816961 = true)
(invOdd_0_0 : tree true 17 1 0 1716841910146256242328924544641 2575262865219384363493386816961 = true) : ∀ r : ℕ, r < 2*3^17 →
    (∃ i < 57, 2^r / 3^i % 3 = 0) ∧
    (r ≠ 1 → r ≠ 3 → ∃ i < 57, ((3^64+1)/2)^r / 3^i % 3 = 0) := by
  intro r le
  let I : ℕ := (3^64+1)/2
  obtain ⟨j,h⟩ : ∃ j, r=2*j ∨ r=2*j+1 := ⟨r/2,by omega⟩
  have lj : j < 3^17 := by omega
  rcases h with h|h
  · rw [h,pow_mul 2 2,pow_mul ((3^64+1)/2) 2]
    constructor
    · simpa only [one_mul,zero_add,pow_zero] using
        correct (B:=2^2) 1 false (by decide) (by decide) 17 0 0 1 4 j
          rfl (by decide) (by decide) lj (by simp) even_0_0
    intro _ _
    simpa only [one_mul,zero_add,pow_zero,I] using
      correct (B:=I^2) 1 false (by decide) (by decide) 17 0 0 1 2575262865219384363493386816961 j
        rfl (by decide) (by decide) lj (by simp) invEven_0_0
  · rw [h,pow_succ' 2 (2*j),pow_succ' ((3^64+1)/2) (2*j),pow_mul 2 2,pow_mul ((3^64+1)/2) 2]
    constructor
    · simpa only [one_mul,zero_add,pow_zero] using
        correct (B:=2^2) 2 false (by decide) (by decide) 17 0 0 2 4 j
          rfl (by decide) (by decide) lj (by simp) odd_0_0
    intro a b
    simpa only [one_mul,zero_add,pow_zero,I] using
      correct (B:=I^2) I true (by decide) (by decide) 17 0 0 1716841910146256242328924544641 2575262865219384363493386816961 j
        rfl (by decide) (by decide) lj (by simp; omega) invOdd_0_0

end SignedTree

theorem OMA.solution : OMA.R_OeisA104320_conjecture_R2.H1 := by
  exact SignedTree.signed_result SignedTree.even_0_0 SignedTree.odd_0_0
    SignedTree.invEven_0_0 SignedTree.invOdd_0_0

