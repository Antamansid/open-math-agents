import FormalConjectures.OEIS.«259667»
import Mathlib

/-! Two-sided exclusions near large powers of three. At offsets 0,1,4, the next
64 digits after the low block are given by a fixed linear map. -/
namespace OMA.R_OeisA259667_conjecture_2_R3
open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/reductions/OeisA259667.conjecture_2.R1.lean#L29-L121 (via LTS Wiki)
-- Catalan and Lucas lemmas through catFive by @marcusbuffett.
private lemma cb3 (n : ℕ) : n.centralBinom % 3 =
    if 2 ∈ digits 3 n then 0 else if n%2 = 0 then 1 else 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · decide
    have step := ih (n/3) (Nat.div_lt_self hn (by decide))
    have luc : n.centralBinom % 3 =
        (((2*n)%3).choose (n%3) * ((2*n)/3).choose (n/3)) % 3 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [luc, Nat.digits_def' (by decide) hn]
    simp only [List.mem_cons]
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with r | r | r
    · have h : (2*n)/3 = 2*(n/3) := by omega
      rw [r,h,show (2*n)%3=0 by omega]
      simp only [Nat.choose_zero_right, one_mul, Nat.reduceEqDiff, false_or]
      exact step.trans (by rw [show n%2=(n/3)%2 by omega])
    · rw [r,show (2*n)/3 = 2*(n/3) by omega, show (2*n)%3=2 by omega]
      change (2*(n/3).centralBinom)%3 = _
      rw [Nat.mul_mod, step]
      by_cases d : 2 ∈ digits 3 (n/3) <;> by_cases e : (n/3)%2=0 <;>
        simp [d,e, show n%2 = (if (n/3)%2=0 then 1 else 0) by split <;> omega]
    · rw [r,show (2*n)%3=1 by omega]
      simp

private lemma chooseOdd (k j : ℕ) (hj : j < 2^k) :
    (2^k-1).choose j % 2 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction k generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    subst j
    decide
  | succ k ih =>
    have p : 0 < 2^k := by positivity
    have luc : (2^(k+1)-1).choose j % 2 =
      (((2^(k+1)-1)%2).choose (j%2) * ((2^(k+1)-1)/2).choose (j/2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [pow_succ] at hj luc ⊢
    rw [luc,show (2^k*2-1)%2=1 by omega,show (2^k*2-1)/2=2^k-1 by omega]
    have one : (1:ℕ).choose (j%2) = 1 := by
      rcases (show j%2=0 ∨ j%2=1 by omega) with e|e <;> rw [e] <;> decide
    rw [one, one_mul, ih (j/2) (by omega)]

private lemma catOdd (k : ℕ) : catalan (2^k-1) % 2 = 1 := by
  let n := 2^k-1
  have pos : 0<2^k := by positivity
  have h : (2*n+1)*catalan n = (2*n+1).choose (n+1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    calc
      (2*n+1)*catalan n*(n+1) = (2*n+1)*n.centralBinom := by
        rw [← succ_mul_catalan_eq_centralBinom]; ring
      _ = _ := Nat.add_one_mul_choose_eq (2*n) n
  have eq : 2*n+1 = 2^(k+1)-1 := by dsimp [n]; rw [pow_succ]; omega
  have c := chooseOdd (k+1) (n+1) (by dsimp [n]; rw [pow_succ]; omega)
  rw [← eq, ← h, Nat.mul_mod, show (2*n+1)%2=1 by omega,one_mul,Nat.mod_mod] at c
  exact c

private lemma twoModThree (k : ℕ) : 2^k%3 = (if k%2=0 then 1 else 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> first | decide | omega

private theorem catFive (k : ℕ) :
    OeisA259667.a (2^k-1) = 5 ↔ 0 < k ∧ 2 ∉ digits 3 (2^k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [OeisA259667.a_0]
  let n := 2^k-1
  have pn : 1 < 2^k := one_lt_pow₀ (by decide) hk.ne'
  have e : n+1 = 2^k := by dsimp [n]; omega
  have e2 : 2^k % 2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [pow_succ]
  have p2 : n%2=1 := by dsimp [n]; omega
  have eq := congrArg (· % 3) (succ_mul_catalan_eq_centralBinom n)
  change ((n+1)*catalan n)%3 = n.centralBinom%3 at eq
  rw [Nat.mul_mod, e, twoModThree, cb3, if_neg (by omega : ¬n%2=0)] at eq
  have odd := catOdd k
  change catalan n % 2 = 1 at odd
  change catalan n%6 = 5 ↔ _
  rw [Nat.digits_def' (by decide) (show 0<2^k by omega), List.mem_cons, twoModThree]
  have dig : digits 3 n = n%3 :: digits 3 (n/3) := Nat.digits_def' (by decide) (by omega)
  simp only [dig, List.mem_cons] at eq
  have z := twoModThree k
  have q : n/3 = 2^k/3 := by split at z <;> omega
  rw [q] at eq
  have con : catalan n % 3 = (catalan n % 6) % 3 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)).symm
  rw [con] at eq
  have cmax := Nat.mod_lt (catalan n) (by decide : 0<6)
  by_cases even : k%2=0 <;> by_cases bad : 2 ∈ digits 3 (2^k/3) <;>
    simp [even,bad,hk] at eq z ⊢ <;> (try split_ifs at eq) <;> omega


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

private theorem parts (d : ℕ) : ∃ c : ℕ, 4^(3^d) = 1+3^(d+1)*c := by
  have pp : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp (per d).symm
  exact ⟨v,by omega⟩

private theorem residue (d : ℕ) (hd : 63 ≤ d) :
    4^(3^d) ≡ 1+3^(d+1)*1968378766377585246718806617899 [MOD 3^(d+1)*3^64] := by
  let c : ℕ → ℕ := Nat.rec 1 (fun i a => (a+3^(i+1)*(a^2+3^i*a^3)) % 3^64)
  have step (i : ℕ) : 4^(3^i) ≡ 1+3^(i+1)*c i [MOD 3^(i+1)*3^64] := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨w,hw⟩ := parts i
      rw [hw] at ih
      have u := Nat.ModEq.mul_left_cancel' (by positivity : 3^(i+1)≠0) (ih.add_left_cancel' 1)
      have t := u.add (((u.pow 2).add ((u.pow 3).mul_left (3^i))).mul_left (3^(i+1)))
      have eq : 4^(3^(i+1)) = 1+3^(i+1+1)*(w+3^(i+1)*(w^2+3^i*w^3)) := by
        rw [pow_succ 3 i,pow_mul 4,hw,pow_succ 3 (i+1),pow_succ 3 i]
        ring
      rw [eq]
      exact ((t.trans (Nat.mod_modEq _ _).symm).mul_left' (3^(i+1+1))).add_left _
  have stable (i : ℕ) (hi : 63 ≤ i) :
      c i ≡ 1968378766377585246718806617899 [MOD 3^64] := by
    induction i,hi using Nat.le_induction with
    | base => unfold c; decide +kernel
    | succ i hi ih =>
      have z := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 (by omega : 64 ≤ i+1))
      have e := ih.add (z.mul_right ((c i)^2+3^i*(c i)^3))
      rw [zero_mul,add_zero] at e
      exact (Nat.mod_modEq _ _).trans e
  exact (step d).trans (((stable d hd).mul_left' _).add_left _)

private theorem scaled (d t : ℕ) (hd : 63 ≤ d) :
    4^(3^d*t) ≡ 1+3^(d+1)*(1968378766377585246718806617899*t) [MOD 3^(d+1)*3^64] := by
  let L := 3^(d+1)
  let C := 1968378766377585246718806617899
  change 4^(3^d*t) ≡ 1+L*(C*t) [MOD L*3^64]
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ,pow_add]
    refine (ih.mul (residue d hd)).trans ?_
    have z : L*L*(C*C*t) ≡ 0 [MOD L*3^64] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
        (Nat.mul_dvd_mul_left L (pow_dvd_pow 3 (by omega : 64 ≤ d+1))) _)
    change (1+L*(C*t))*(1+L*C) ≡ _ [MOD L*3^64]
    rw [show (1+L*(C*t))*(1+L*C)=1+L*(C*(t+1))+L*L*(C*C*t) by ring]
    simpa only [add_zero] using z.add_left (1+L*(C*(t+1)))

private theorem digit {m i : ℕ} (h : m / 3^i % 3 = 2) : 2 ∈ Nat.digits 3 m := by
  have hg := Nat.getD_digits m i (b := 3) (by decide)
  rw [h] at hg
  by_cases hi : i < (Nat.digits 3 m).length
  · rw [List.getD_eq_getElem _ _ hi] at hg
    exact hg ▸ List.getElem_mem (l := Nat.digits 3 m) hi
  rw [List.getD_eq_default _ _ (by omega)] at hg
  omega

private theorem forward {r j t d i : ℕ} (e : j=3^d*t+r) (hi : i ≤ d) :
    4^j / 3^i % 3 = 4^r / 3^i % 3 := by
  apply at_digit
  rw [e,pow_add 4 _ r,pow_mul 4]
  have h := ((per d).pow t).of_dvd (pow_dvd_pow 3 (show i+1 ≤ d+1 by omega))
  simpa only [one_pow,one_mul] using h.mul_right (4^r)

private theorem backward {r j t d i : ℕ} (e : j+r=3^d*t) (hi : i ≤ d) (l : i < 59) :
    4^j / 3^i % 3 = 2575262865219384363493386816961^r / 3^i % 3 := by
  have inv : 4*2575262865219384363493386816961 ≡ 1 [MOD 3^(i+1)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 (show i+1 ≤ 64 by omega))
      (show 4*2575262865219384363493386816961 ≡ 1 [MOD 3^64] by decide)
  have g : 4^(j+r) ≡ 1 [MOD 3^(i+1)] := by
    rw [e,pow_mul]
    simpa only [one_pow] using ((per d).pow t).of_dvd (pow_dvd_pow 3 (show i+1 ≤ d+1 by omega))
  apply at_digit
  have u := (inv.pow r).mul_left (4^j)
  rw [mul_pow,one_pow,mul_one,← mul_assoc,← pow_add] at u
  exact u.symm.trans (by simpa only [one_mul] using g.mul_right (2575262865219384363493386816961^r))

private theorem upper {r j t d i : ℕ} (e : j=3^d*t+r) (hr : r ≤ 4) (hd : 63 ≤ d)
    (hi : i < 64) :
    4^j / 3^(d+1+i) % 3 =
      1968378766377585246718806617899*(t*4^r%3^64) / 3^i % 3 := by
  let C := 1968378766377585246718806617899
  let L := 3^(d+1)
  have pos : 0 < L := by unfold L; positivity
  have size : 4^r < L := (Nat.pow_le_pow_right (by decide) hr).trans_lt
    (lt_of_lt_of_le (by decide : 4^4 < 3^6) (Nat.pow_le_pow_right (by decide) (by omega)))
  have eq : 4^j ≡ 4^r+L*(C*(t*4^r%3^64)) [MOD L*3^64] := by
    rw [e,pow_add 4 _ r]
    refine ((scaled d t hd).mul_right _).trans ?_
    change (1+L*(C*t))*4^r ≡ _ [MOD L*3^64]
    rw [show (1+L*(C*t))*4^r=4^r+L*(C*(t*4^r)) by ring]
    exact (((Nat.mod_modEq _ _).symm.mul_left C).mul_left' L).add_left _
  have sub : 3^(d+1+i+1) ∣ L*3^64 := by
    unfold L
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [at_digit (eq.of_dvd sub),pow_add 3 (d+1),← Nat.div_div_eq_div_mul]
  change ((4^r+L*(C*(t*4^r%3^64)))/L)/3^i%3=_
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt size,zero_add]

def H1 : Prop :=
  ∀ r : ℕ, r < 3^19 →
    (r ≠ 0 → r ≠ 1 → r ≠ 4 → ∃ i < 59, 4^r / 3^i % 3 = 2) ∧
    (0 < r → ∃ i < 59, 2575262865219384363493386816961^r / 3^i % 3 = 2)

def H2 : Prop :=
  ∀ u : ℕ, 0 < u → u < 3^19 →
    ∃ i < 64, 1968378766377585246718806617899*u / 3^i % 3 = 2

def H3 : Prop :=
  ∀ j : ℕ, 3^19 ≤ j →
    (∀ d t r : ℕ, 63 ≤ d → 0 < t →
      (j+r=3^d*t → 0 < r → 3^19 ≤ r) ∧
      (j=3^d*t+r → r < 3^19 →
        (r=0 ∨ r=1 ∨ r=4) ∧
        (t*4^r%3^64=0 ∨ 3^19 ≤ t*4^r%3^64))) →
    2 ∈ Nat.digits 3 (4^j)

theorem main : H1 → H2 → H3 → type_of% @OeisA259667.conjecture_2 := by
  intro sides linear rest k
  rw [catFive]
  constructor
  · rintro ⟨pos,miss⟩
    have unit : 2^k%3 ≠ 2 := fun h => miss (digit (i:=0) (by simpa using h))
    rw [twoModThree] at unit
    have even : k%2=0 := by split at unit <;> simp_all only [ne_eq,not_true_eq_false]
    let j := k/2
    have eq : k=2*j := by unfold j; omega
    rw [eq,pow_mul,show 2^2=4 by decide] at miss
    by_cases small : j < 3^19
    · by_contra! h
      obtain ⟨i,_,u⟩ := (sides j small).1 (by omega) (by omega) (by omega)
      exact miss (digit u)
    exfalso
    apply miss
    apply rest j (by omega)
    intro d t r hd ht
    constructor
    · intro e rp
      by_contra! lt
      obtain ⟨i,hi,y⟩ := (sides r lt).2 rp
      exact miss (digit ((backward e (by omega : i ≤ d) hi).trans y))
    · intro e lt
      have ex : r=0 ∨ r=1 ∨ r=4 := by
        by_contra! h
        obtain ⟨i,hi,y⟩ := (sides r lt).1 h.1 h.2.1 h.2.2
        exact miss (digit ((forward e (by omega : i ≤ d)).trans y))
      refine ⟨ex,?_⟩
      by_contra! h
      obtain ⟨i,hi,y⟩ := linear (t*4^r%3^64) (by omega) h.2
      exact miss (digit ((upper e (by omega) hd hi).trans y))
  · rintro (rfl|rfl) <;> decide

end OMA.R_OeisA259667_conjecture_2_R3

