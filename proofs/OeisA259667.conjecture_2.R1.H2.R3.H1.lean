import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R3
import Mathlib

/-! Digit obstruction for sums of three powers of three.
Inspired by Yi Yu, aiXiv 2612.02173. All finite checks are proved below. -/
namespace ThreePowers
open Nat

def P : ℕ := 3^22
def b : ℕ := 10342676962
def F (i : ℕ) := 2^(3^i)
def L (i : ℕ) := 3^(i+1)
def modF (m : ℕ) : ℕ → ℕ
  | 0 => 2%m
  | i+1 => (modF m i)^3%m

theorem modF_ok (m i : ℕ) : modF m i ≡ F i [MOD m] := by
  induction i with
  | zero => simpa [modF,F] using Nat.mod_modEq 2 m
  | succ i ih =>
    rw [modF,show F (i+1)=F i^3 by unfold F; rw [pow_succ 3 i,pow_mul]]
    exact (Nat.mod_modEq _ _).trans (ih.pow 3)

theorem shift (i : ℕ) (hi : 21 ≤ i) : F i + 1 ≡ L i*b [MOD L i*P] := by
  induction i,hi using Nat.le_induction with
  | base =>
    exact ((modF_ok (L 21*P) 21).symm.add_right 1).trans (by decide +kernel)
  | succ i hi ih =>
    have dvd : P ∣ L i := pow_dvd_pow 3 (by omega : 22 ≤ i+1)
    have h : L i ∣ F i + 1 :=
      (ih.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
    have q := mul_dvd_mul h (dvd_trans dvd h)
    have tr : 3*(F i+1)^2 ≡ 0 [MOD 3*(L i*P)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left _ (by rwa [pow_two]))
    have cube : (F i+1)^3 ≡ 0 [MOD 3*(L i*P)] := by
      have u : 3 ∣ F i+1 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero i)) h
      rw [pow_succ',pow_two]
      exact Nat.modEq_zero_iff_dvd.mpr (mul_dvd_mul u q)
    have t := (cube.add (ih.mul_left' 3))
    rw [show (F i+1)^3+3*(F i+1)=F (i+1)+1+3*(F i+1)^2 by
      rw [show F (i+1)=F i^3 by unfold F; rw [pow_succ 3 i,pow_mul]]; ring,zero_add] at t
    rw [show L (i+1)=3*L i by unfold L; rw [pow_succ'],mul_assoc 3,mul_assoc 3]
    exact ((Nat.ModEq.refl (F (i+1)+1)).add tr.symm |>.trans t) |>.of_dvd (dvd_refl _)

def has (x : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => x%3 == 2 || has (x/3) n

theorem has_ok (x n : ℕ) (h : has x n = true) : ∃ a < n, x/3^a%3 = 2 := by
  induction n generalizing x with
  | zero => simp [has] at h
  | succ n ih =>
    rw [has,Bool.or_eq_true] at h
    rcases h with t|t
    · exact ⟨0,by omega,by simpa using t⟩
    obtain ⟨a,u,v⟩ := ih _ t
    exact ⟨a+1,by omega,by rw [pow_succ',← Nat.div_div_eq_div_mul]; exact v⟩

def A (a c : ℕ) := (b*(1+3^a+3^c)+P-1)*((P+1)/2)
def B (i a : ℕ) := P - (2^(3^i-1)*b*(1+3^a))%P
def M : ℕ := 3^51
def D (i j k : ℕ) := modF M i*modF M j*modF M k*((M+1)/2)%M

theorem highA : (List.range 23).all (fun a =>
    (List.range 23).all (fun c => has (A a c) 22)) = true := by decide +kernel

theorem highB : (List.range 3).all (fun i =>
    (List.range 23).all (fun a => has (B i a) 22)) = true := by decide +kernel

theorem mid : (List.range 21).all (fun i =>
    decide (i < 3) || has (D i 51 51) 26) = true := by decide +kernel

def line (i j : ℕ) := (List.range 52).all (fun a =>
    decide (a < j ∨ 3^i+3^j+3^a = 3 ∨ 3^i+3^j+3^a = 9) || has (D i j a) (j+26))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem low : (List.range 21).all (fun i => (List.range 26).all (fun j =>
    decide (j < i) || line i j)) = true := by decide +kernel

theorem digit_eq {x y m : ℕ} (e : x ≡ y [MOD 3^m]) (a : ℕ) (h : a < m) :
    x/3^a%3 = y/3^a%3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y,← pow_succ]
  exact congrArg (fun z => z/3^a) (show x % 3^(a+1) = y % 3^(a+1) from
    e.of_dvd (pow_dvd_pow _ h))

theorem move {x y m : ℕ} (e : x ≡ y [MOD 3^m]) (h : has y m = true) :
    ∃ a < m, x/3^a%3 = 2 := by
  obtain ⟨i,u,v⟩ := has_ok y m h
  exact ⟨i,u,(digit_eq e i u).trans v⟩

theorem block (d x u v : ℕ) (lt : u < L d)
    (e : x ≡ u+L d*v [MOD L d*P]) (h : has v 22 = true) :
    ∃ a < d+23, x/3^a%3 = 2 := by
  obtain ⟨i,l,p⟩ := has_ok v 22 h
  unfold L P at e
  rw [← pow_add] at e
  refine ⟨d+1+i,by omega,?_⟩
  rw [digit_eq e _ (by omega : d+1+i < d+1+22),pow_add 3 (d+1),← Nat.div_div_eq_div_mul]
  change ((u+L d*v)/L d)/3^i%3=2
  rw [Nat.add_mul_div_left _ _ (by unfold L; positivity),Nat.div_eq_of_lt lt,zero_add]
  exact p

theorem oddL (d : ℕ) : Odd (L d) := (show Odd (3:ℕ) by decide).pow

theorem half (i j k : ℕ) :
    2 * 2^(3^i+3^j+3^k-1) = F i*F j*F k := by
  unfold F
  rw [← pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity)),
    pow_add,pow_add 2 (3^i)]

theorem castF (d a : ℕ) (hd : 21 ≤ d) :
    F (d+a) + 1 ≡ L d * (b*3^(min a 22)) [MOD L d*P] := by
  have eq : L (d+a) = L d * 3^a := by unfold L; rw [← pow_add]; ring_nf
  have u := shift (d+a) (by omega)
  rw [eq] at u
  have e := u.of_dvd (mul_dvd_mul (dvd_mul_right (L d) (3^a)) (dvd_refl P))
  have g : 3^a ≡ 3^(min a 22) [MOD P] := by
    rcases le_total a 22 with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 h)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  refine e.trans ?_
  rw [mul_assoc,mul_comm (3^a)]
  exact (g.mul_left b).mul_left' (L d)

theorem three {R : Type} [CommRing R] (l s x y : R) (h : l^2=0) :
    (l*s-1)*(l*(s*x)-1)*(l*(s*y)-1) + 1 = l*(s*(1+x+y)) := by
  linear_combination (l*s^3*x*y-s^2*(x+y+x*y))*h

theorem two {R : Type} [CommRing R] (l s x w : R) (h : l^2=0) :
    w*(l*s-1)*(l*(s*x)-1) + l*(w*s*(1+x)) = w := by
  linear_combination w*s^2*x*h

theorem alpha (a c : ℕ) : 2*A a c+1 ≡ b*(1+3^a+3^c) [MOD P] := by
  let v := b*(1+3^a+3^c)
  have eq : v+P-1+1=v+P := Nat.sub_add_cancel (by unfold P; omega)
  have h : 2*((P+1)/2)=P+1 := by decide
  change 2*((v+P-1)*((P+1)/2))+1 ≡ v [MOD P]
  rw [mul_left_comm,h,show (v+P-1)*(P+1)+1 = P*(v+P-1+1)+v by nlinarith]
  exact Nat.ModEq.modulus_mul_add

theorem beta (i a : ℕ) : B i a + 2^(3^i-1)*b*(1+3^a) ≡ 0 [MOD P] := by
  let v := 2^(3^i-1)*b*(1+3^a)
  have h := Nat.mod_lt v (by unfold P; decide : 0 < P)
  change P-v%P+v ≡ 0 [MOD P]
  exact ((Nat.mod_modEq v P).symm.add_left (P-v%P)).trans
    (by rw [Nat.sub_add_cancel h.le]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem threeNat (x y z l p s u v : ℕ) (h : p ∣ l)
    (a : x+1 ≡ l*s [MOD l*p]) (e : y+1 ≡ l*(s*u) [MOD l*p])
    (c : z+1 ≡ l*(s*v) [MOD l*p]) :
    x*y*z+1 ≡ l*(s*(1+u+v)) [MOD l*p] := by
  rw [← ZMod.natCast_eq_natCast_iff] at a e c ⊢
  push_cast at a e c ⊢
  have t : (l:ZMod (l*p))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rw [eq_sub_of_add_eq a,eq_sub_of_add_eq e,eq_sub_of_add_eq c]
  exact three _ _ _ _ t

theorem twoNat (x y l p s u w : ℕ) (h : p ∣ l)
    (a : x+1 ≡ l*s [MOD l*p]) (e : y+1 ≡ l*(s*u) [MOD l*p]) :
    w*x*y + l*(w*s*(1+u)) ≡ w [MOD l*p] := by
  rw [← ZMod.natCast_eq_natCast_iff] at a e ⊢
  push_cast at a e ⊢
  have t : (l:ZMod (l*p))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rw [eq_sub_of_add_eq a,eq_sub_of_add_eq e]
  exact two _ _ _ _ t

theorem caseA (i j k : ℕ) (u : i ≤ j) (v : j ≤ k) (hi : 21 ≤ i) :
    ∃ a < j+26, 2^(3^i+3^j+3^k-1)/3^a%3 = 2 := by
  let a := min (j-i) 22
  let c := min (k-i) 22
  have t := threeNat (F i) (F j) (F k) (L i) P b (3^a) (3^c)
    (pow_dvd_pow _ (by omega : 22 ≤ i+1)) (shift i hi)
    (by simpa only [Nat.add_sub_of_le u] using castF i (j-i) hi)
    (by simpa only [Nat.add_sub_of_le (u.trans v)] using castF i (k-i) hi)
  have odd := Nat.odd_iff.mp (oddL i)
  have form : L i*(2*A a c+1)=2*(L i/2+L i*A a c)+1 := by
    have e : L i=2*(L i/2)+1 := by omega
    nlinarith
  have p := ((alpha a c).mul_left' (L i)).symm
  rw [form] at p
  have h := t.trans p
  rw [← half] at h
  have cop : Nat.Coprime (L i*P) 2 := Nat.coprime_two_right.mpr
    ((oddL i).mul (by decide : Odd P))
  have small : L i/2 < L i := Nat.div_lt_self (by unfold L; positivity) (by decide)
  have tab := List.all_eq_true.mp (List.all_eq_true.mp highA a
    (List.mem_range.mpr (by unfold a; omega))) c (List.mem_range.mpr (by unfold c; omega))
  obtain ⟨q,hq,e⟩ := block i _ _ _ small
    (Nat.ModEq.cancel_left_of_coprime cop (h.add_right_cancel' 1)) tab
  exact ⟨q,by omega,e⟩

theorem caseB (i j k : ℕ) (v : j ≤ k) (hi : i < 3) (hj : 26 ≤ j) :
    ∃ a < j+26, 2^(3^i+3^j+3^k-1)/3^a%3 = 2 := by
  let a := min (k-j) 22
  let w := 2^(3^i-1)
  have t := twoNat (F j) (F k) (L j) P b (3^a) w
    (pow_dvd_pow _ (by omega : 22 ≤ j+1)) (shift j (by omega))
    (by simpa only [Nat.add_sub_of_le v] using castF j (k-j) (by omega))
  have u := ((beta i a).mul_left' (L j)).add_left w
  rw [mul_zero,add_zero,mul_add,← add_assoc] at u
  have h := Nat.ModEq.add_right_cancel' _ (t.trans u.symm)
  have sm : w < L j := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 6 ≤ j+1))
    unfold w
    interval_cases i <;> decide
  have tab := List.all_eq_true.mp (List.all_eq_true.mp highB i
    (List.mem_range.mpr hi)) a (List.mem_range.mpr (by unfold a; omega))
  obtain ⟨q,hq,e⟩ := block j _ _ _ sm h tab
  have eq : 2^(3^i+3^j+3^k-1)=w*F j*F k := by
    have p : 0 < (3:ℕ)^i := by positivity
    unfold F w
    rw [← pow_add,← pow_add,show 3^i+3^j+3^k-1=3^i-1+3^j+3^k by
      obtain ⟨z,r⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      rw [r,Nat.succ_add,Nat.succ_add,Nat.succ_sub_one,Nat.succ_sub_one]]
  exact ⟨q,by omega,by rw [eq]; exact e⟩

theorem saturate (i m : ℕ) (h : 21 ≤ i) (le : m ≤ i+1) :
    F i+1 ≡ 0 [MOD 3^m] := by
  have dv : 3^m ∣ L i := pow_dvd_pow _ le
  exact ((shift i h).of_dvd (dvd_mul_of_dvd_left dv P)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _))

theorem replace (m i : ℕ) (hm : m ≤ 51) (hi : 26 ≤ i) (hi' : m ≤ i+1) :
    F i ≡ F 51 [MOD 3^m] := Nat.ModEq.add_right_cancel' 1
      ((saturate i m (by omega) hi').trans (saturate 51 m (by decide) (by omega)).symm)

theorem table (i j k j' k' m : ℕ) (hm : m ≤ 51)
    (hj : F j ≡ F j' [MOD 3^m]) (hk : F k ≡ F k' [MOD 3^m]) :
    2^(3^i+3^j+3^k-1) ≡ D i j' k' [MOD 3^m] := by
  have dvd : 3^m ∣ M := pow_dvd_pow _ hm
  let v := modF M i * modF M j' * modF M k'
  have e : v ≡ F i*F j*F k [MOD 3^m] :=
    (((modF_ok M i).mul (modF_ok M j')).mul (modF_ok M k')).of_dvd dvd |>.trans
      (((Nat.ModEq.refl _).mul hj.symm).mul hk.symm)
  have w : 2 * D i j' k' ≡ v [MOD M] := by
    refine ((Nat.mod_modEq (v*((M+1)/2)) M).mul_left 2).trans ?_
    rw [mul_left_comm,show 2*((M+1)/2)=M+1 by decide,mul_add,mul_one,mul_comm v M]
    exact Nat.ModEq.modulus_mul_add
  apply Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left m)
  rw [half]
  exact ((w.of_dvd dvd).trans e).symm

theorem caseC (i j k : ℕ) (v : j ≤ k) (hi : 3 ≤ i) (u : i < 21) (hj : 26 ≤ j) :
    ∃ a < j+26, 2^(3^i+3^j+3^k-1)/3^a%3 = 2 := by
  have h := List.all_eq_true.mp mid i (List.mem_range.mpr u)
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,l,e⟩ := move (table i j k 51 51 26 (by decide)
    (replace _ _ (by decide) hj (by omega)) (replace _ _ (by decide) (by omega) (by omega)))
      (h.resolve_left (by omega))
  exact ⟨a,by omega,e⟩

theorem caseD (i j k : ℕ) (u : i ≤ j) (v : j ≤ k) (hi : i < 21) (hj : j < 26)
    (ne : 3^i+3^j+3^k ≠ 3) (ne' : 3^i+3^j+3^k ≠ 9) :
    ∃ a < j+26, 2^(3^i+3^j+3^k-1)/3^a%3 = 2 := by
  let z := min k 51
  have g : F k ≡ F z [MOD 3^(j+26)] := by
    unfold z
    rcases le_total k 51 with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact replace _ _ (by omega) (by omega) (by omega)
  have w : ¬ (z < j ∨ 3^i+3^j+3^z = 3 ∨ 3^i+3^j+3^z = 9) := by
    unfold z
    rcases le_total k 51 with h|h
    · rw [min_eq_left h]; omega
    rw [min_eq_right h]
    have gt : 9 < 3^i+3^j+(3:ℕ)^51 :=
      lt_of_lt_of_le (by decide : 9 < (3:ℕ)^51) (Nat.le_add_left _ _)
    exact not_or.mpr ⟨not_lt.mpr (by omega),not_or.mpr
      ⟨(lt_trans (by decide : 3 < 9) gt).ne',gt.ne'⟩⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp low i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  have ht := List.all_eq_true.mp (h.resolve_left (by omega)) z
    (List.mem_range.mpr (by unfold z; omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at ht
  exact move (table i j k j z _ (by omega) (Nat.ModEq.refl _) g) (ht.resolve_left w)

theorem triple (i j k : ℕ) (u : i ≤ j) (v : j ≤ k)
    (ne : 3^i+3^j+3^k ≠ 3) (ne' : 3^i+3^j+3^k ≠ 9) :
    ∃ a < j+26, 2^(3^i+3^j+3^k-1)/3^a%3 = 2 := by
  by_cases h : 21 ≤ i
  · exact caseA i j k u v h
  by_cases g : j < 26
  · exact caseD i j k u v (by omega) g ne ne'
  by_cases m : i < 3
  · exact caseB i j k v m (by omega)
  exact caseC i j k v (by omega) (by omega) (by omega)

theorem miss (x n : ℕ) (h : has x n = false) :
    ∀ a < n, x/3^a%3 ≠ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [has,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
    rintro (_|a) ha
    · simpa using h.1
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact ih _ h.2 a (by omega)


def attains (i j k : ℕ) : Prop :=
  let x := 2^(3^i+3^j+3^k-1)
  x/3^(j+25)%3 = 2 ∧ ∀ a < j+25, x/3^a%3 ≠ 2

theorem atIndex (i j k : ℕ) (hj : j+25 < 51)
    (f : has (D i j k) (j+25) = false) (s : D i j k / 3^(j+25) % 3 = 2) :
    attains i j k := by
  have u := table i j k j k 51 le_rfl (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  refine ⟨(digit_eq u (j+25) hj).trans s,?_⟩
  intro a ha
  exact fun t => miss _ _ f a ha ((digit_eq u a (lt_trans ha hj)).symm.trans t)

theorem sharp : attains 20 23 29 :=
  atIndex 20 23 29 (by decide) (by decide +kernel) (by decide +kernel)

theorem powerEq (d a e : ℕ) (hd : 21 ≤ d) (eq : a ≡ e [MOD 2*3^d]) :
    2^a ≡ 2^e [MOD 3^(d+1)] := by
  have h := saturate d (d+1) hd le_rfl
  have per : 2^(2*3^d) ≡ 1 [MOD 3^(d+1)] := by
    have q := h.mul h
    change (F d+1)*(F d+1) ≡ 0*0 [MOD 3^(d+1)] at q
    have v := Nat.ModEq.add_right_cancel' (2*(F d+1))
      (show F d^2 + 2*(F d+1) ≡ 1 + 2*(F d+1) [MOD 3^(d+1)] by
        rw [show F d^2 + 2*(F d+1)=(F d+1)*(F d+1)+1 by ring,add_comm 1]
        exact ((q.add_right 1).trans (by simpa using (h.mul_left 2).symm.add_right 1)))
    rw [mul_comm,pow_mul]
    exact v
  have red (x : ℕ) : 2^x ≡ 2^(x%(2*3^d)) [MOD 3^(d+1)] := by
    conv_lhs => rw [← Nat.mod_add_div x (2*3^d),pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (per.pow (x/(2*3^d))).mul_left (2^(x%(2*3^d)))
  exact (red a).trans (by rw [show a%(2*3^d)=e%(2*3^d) from eq]; exact (red e).symm)

theorem classes (i j k : ℕ) (u : i ≤ j) (v : j ≤ k)
    (ne : 3^i+3^j+3^k ≠ 3) (ne' : 3^i+3^j+3^k ≠ 9)
    (n : ℕ) (eq : n ≡ 3^i+3^j+3^k-1 [MOD 2*3^(j+25)]) :
    ∃ a ≤ j+25, 2^n/3^a%3 = 2 := by
  obtain ⟨a,ha,h⟩ := triple i j k u v ne ne'
  exact ⟨a,by omega,(digit_eq (powerEq (j+25) _ _ (by omega) eq) a ha).trans h⟩

end ThreePowers

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H2_R3.H1 := by
  exact ThreePowers.classes
