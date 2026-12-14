import OMAReductions.R_oeis_a387889_R1_H4_R1_H2_R1
import Mathlib

/-! Arithmetic constraints on odd perfect powers separated by eight. -/

namespace GapEight

theorem factor (a b y : ℕ) (ha : 0 < a) (h : a*b = y^2)
    (hg : a.gcd b ∣ 12) : ∃ d r : ℕ, d ∣ 12 ∧ a = d*r^2 := by
  obtain ⟨r,t,hc,hr,ht⟩ := Nat.exists_coprime a y
  let g := a.gcd y
  change a = r*g at hr
  change y = t*g at ht
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y ha
  have rp : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at hr;omega)
  have he : r*b = g*t^2 := by
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [hr,ht] at h
    linear_combination h
  have hd : r ∣ g := (hc.pow_right 2).dvd_of_dvd_mul_right
    (by rw [← he]; exact dvd_mul_right ..)
  obtain ⟨d,hd⟩ := hd
  rw [hd] at hr he
  have hb : b = d*t^2 := Nat.eq_of_mul_eq_mul_left rp (by rw [he]; ring)
  have ha' : a = d*r^2 := by rw [hr]; ring
  exact ⟨d,r,(Nat.dvd_gcd (ha' ▸ dvd_mul_right _ _) (hb ▸ dvd_mul_right _ _)).trans hg,ha'⟩

theorem odd_cube_mod {x y : ℕ} (h : x^3 % 8 = y^2 % 8) (ho : Odd y) : x % 8 = 1 := by
  have h8 : ∀ i j : Fin 8, j.val % 2 = 1 → i.val^3%8 = j.val^2%8 → i.val = 1 := by decide
  rw [Nat.pow_mod, Nat.pow_mod y] at h
  apply h8 ⟨x%8,by omega⟩ ⟨y%8,by omega⟩ _ h
  dsimp
  rw [Nat.odd_iff] at ho
  omega

theorem square_mod (r : ℕ) : r^2%8 = 0 ∨ r^2%8 = 1 ∨ r^2%8 = 4 := by
  rw [Nat.pow_mod]
  have h : ∀ i : Fin 8, i.val^2%8 = 0 ∨ i.val^2%8 = 1 ∨ i.val^2%8 = 4 := by decide
  exact h ⟨r%8,by omega⟩

theorem options {d : ℕ} (h : d ∣ 12) :
    d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=6 ∨ d=12 := by
  have h' : ∀ i : Fin 13, i.val ∣ 12 →
      i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=6 ∨ i.val=12 := by decide
  exact h' ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 12) h)⟩ h

theorem no_upper_cube (x y : ℕ) (hy : Odd y) (h : x^3 = y^2 + 8) : False := by
  have hx : 2 < x := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    have hy' : 0 < y := by rw [Nat.odd_iff] at hy;omega
    have := Nat.le_self_pow (by decide : 2 ≠ 0) y
    omega
  have hm := odd_cube_mod (x := x) (y := y) (by omega) hy
  let a := x-2
  have he : x = a+2 := by unfold a;omega
  let b := a^2+6*a+12
  have eq : a*b = y^2 := by unfold b; rw [he] at h; nlinarith
  have hg : a.gcd b ∣ 12 := by
    have h₁ := Nat.gcd_dvd_left a b
    have h₂ := Nat.gcd_dvd_right a b
    have hd : a.gcd b ∣ a^2+6*a :=
      Nat.dvd_add (h₁.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_right h₁ 6)
    exact (Nat.dvd_add_iff_right hd).mpr h₂
  obtain ⟨d,r,hd,hr⟩ := factor a b y (by omega) eq hg
  have := square_mod r
  rcases options hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem lower_cube (x y : ℕ) (hy : Odd y) (h : x^3 + 8 = y^2) :
    ∃ r : ℕ, x+2 = 3*r^2 := by
  have hm := odd_cube_mod (x := x) (y := y) (by omega) hy
  let a := x+2
  let b := x^2+4-2*x
  have he : b+2*x = x^2+4 := Nat.sub_add_cancel (by rcases le_total x 2 with e|e <;> nlinarith)
  have eq : a*b = y^2 := by
    unfold a
    linear_combination (x+2)*he + h
  have hg : a.gcd b ∣ 12 := by
    have h₁ := Nat.gcd_dvd_left a b
    have h₂ := Nat.gcd_dvd_right a b
    have hh : b+4*a = a*x+12 := by unfold a; nlinarith
    have hd := Nat.dvd_add h₂ (dvd_mul_of_dvd_right h₁ 4)
    rw [hh] at hd
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h₁ x)).mpr hd
  obtain ⟨d,r,hd,hr⟩ := factor a b y (by unfold a;omega) eq hg
  have := square_mod r
  unfold a at hr
  refine ⟨r,?_⟩
  rcases options hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def miss (n d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, r => decide (r < l)
  | t+1, l, r =>
    if r < l then true else
    let a := (l+r)/2
    if n < a^d then miss n d t l (a-1)
    else if a^d < n then miss n d t (a+1) r
    else false

def mask (d q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (1 <<< (k^d % q)) ||| mask d q k

def passes (n d q : ℕ) : Bool := (mask d q q).testBit (n%q)

theorem passes_power (x d q : ℕ) (hq : 0 < q) : passes (x^d) d q = true := by
  have hh (t : ℕ) : x%q < t → (mask d q t).testBit (x^d%q) = true := by
    induction t with
    | zero => omega
    | succ t ih =>
      intro h
      rw [mask,Nat.testBit_or,Bool.or_eq_true]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with e|e
      · exact Or.inr (ih e)
      · left
        rw [← e,← Nat.pow_mod,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
        simp
  exact hh q (Nat.mod_lt x hq)

def mods (d : ℕ) : List ℕ :=
  if d = 2 then [16,9,5,7,11,13,17,19,23,29,31] else
  if d = 3 then [7,9,13,19,31,37,43,61,67] else
  if d = 5 then [11,31,41,61,71] else []

def away (n d : ℕ) : Bool :=
  (mods d).any (fun q => decide (0 < q) && !passes n d q) || miss n d 36 2 (10^10)
def bound (e : ℕ) := if e ≤ 5 then 10000 else if e ≤ 7 then 720 else
    if e ≤ 11 then 66 else if e ≤ 13 then 35 else if e ≤ 17 then 16 else 12

def check (e b : ℕ) : Bool :=
  if b % 2 = 0 ∨ b < 3 ∨ 10^20 < b^e then true else
  (List.range e).all fun d => if d.Prime then away (b^e+8) d && away (b^e-8) d else true

def segment (e start len : ℕ) :=
  (List.range len).all fun i => check e (start+i)

def testCube (r : ℕ) : Bool :=
  let v := (3*r^2-2)^3
  if 121 < v ∧ v ≤ 10^20 ∧ v % 2 = 1 then away (v+8) 2 else true

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b0 : segment 5 0 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b1 : segment 5 1000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b2 : segment 5 2000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b3 : segment 5 3000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b4 : segment 5 4000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b5 : segment 5 5000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b6 : segment 5 6000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b7 : segment 5 7000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b8 : segment 5 8000 1000 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem b9 : segment 5 9000 1000 = true := by decide +kernel

theorem block : ∀ i : Fin 11, segment 5 (i.val*1000) 1000 = true := by
  intro i
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem others : ∀ i : Fin 42, i.val.Prime → 7 ≤ i.val →
    segment i.val 0 (bound i.val + 1) = true := by decide +kernel

theorem limits : ∀ i : Fin 42, i.val.Prime → 5 ≤ i.val →
    10^20 < (bound i.val + 1)^i.val := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem cubes : (List.range 1250).all testCube = true := by decide +kernel

theorem miss_sound {n d t l r x : ℕ} (h : miss n d t l r = true)
    (hl : l ≤ x) (hr : x ≤ r) : x^d ≠ n := by
  induction t generalizing l r with
  | zero =>
    simp [miss] at h
    omega
  | succ t ih =>
    rw [miss,if_neg (by omega : ¬ r < l)] at h
    dsimp only at h
    split_ifs at h with hc hc'
    · intro hx
      apply ih h hl _ hx
      by_contra! hle
      have hh := Nat.pow_le_pow_left (by omega : (l+r)/2 ≤ x) d
      omega
    · intro hx
      apply ih h _ hr hx
      by_contra! hle
      have hh := Nat.pow_le_pow_left (by omega : x ≤ (l+r)/2) d
      omega

theorem away_sound {x d : ℕ} (hx : 2 ≤ x) (hd : 2 ≤ d) (hu : x^d ≤ 10^20)
    (h : away (x^d) d = true) : False := by
  have he : x ≤ 10^10 := by
    have hh := (Nat.pow_le_pow_right (by omega : 0 < x) hd).trans hu
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  rw [away,Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨q,_,h⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at h
    obtain ⟨hq,hp⟩ := h
    rw [passes_power _ _ _ (of_decide_eq_true hq)] at hp
    contradiction
  exact miss_sound h hx he rfl

theorem get_check (e b : ℕ) (pe : e.Prime) (he : 5 ≤ e) (hbe : b^e ≤ 10^20)
    (hb : 3 ≤ b) : check e b = true := by
  have h42 : e < 42 := by
    by_contra! h
    have hh := (Nat.pow_le_pow_left hb e).trans hbe
    have hw := Nat.pow_le_pow_right (by decide : 0 < 3) h
    exact (by decide : ¬ (3:ℕ)^42 ≤ 10^20) (hw.trans hh)
  have hlim := limits ⟨e,h42⟩ pe he
  have hl : b ≤ bound e := by
    by_contra! h
    exact hlim.not_ge ((Nat.pow_le_pow_left h e).trans hbe)
  by_cases h5 : e = 5
  · subst e
    have hu : b ≤ 10000 := hl
    have h := block ⟨b/1000,by omega⟩
    rw [segment,List.all_eq_true] at h
    have hc := h (b%1000) (List.mem_range.mpr (by omega))
    change check 5 (b/1000*1000 + b%1000) = true at hc
    rwa [show b/1000*1000 + b%1000 = b by omega] at hc
  have h7 : 7 ≤ e := by
    have h6 : e ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ pe)
    omega
  have h := others ⟨e,h42⟩ pe h7
  rw [segment,List.all_eq_true] at h
  simpa using h b (List.mem_range.mpr (Nat.lt_succ_of_le hl))

theorem large (x y d e : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (pd : d.Prime) (pe : e.Prime) (hd : d < e) (h5 : 5 ≤ e)
    (hu : x^d ≤ 10^20) (hv : y^e ≤ 10^20) (ho : Odd y)
    (h : x^d = y^e+8 ∨ x^d+8 = y^e) : False := by
  rw [Nat.odd_iff] at ho
  have hc := get_check e y pe h5 hv (by omega)
  rw [check, if_neg (by omega : ¬ (y%2=0 ∨ y<3 ∨ 10^20 < y^e)), List.all_eq_true] at hc
  have hs := hc d (List.mem_range.mpr hd)
  rw [if_pos pd,Bool.and_eq_true] at hs
  apply away_sound hx pd.two_le hu
  rcases h with h|h
  · rw [h];exact hs.1
  · rw [show x^d = y^e-8 by omega];exact hs.2

theorem cube_case (x y : ℕ) (hy : 2 ≤ y) (oy : Odd y) (ox : Odd x)
    (lo : 121 < x^3) (hu : y^2 ≤ 10^20) (hv : x^3 ≤ 10^20)
    (h : x^3+8 = y^2) : False := by
  obtain ⟨r,hr⟩ := lower_cube x y oy h
  have hsmall : r < 1250 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    have hh := Nat.pow_le_pow_left (by omega : 4687498 ≤ x) 3
    omega
  have hh := List.all_eq_true.mp cubes r (List.mem_range.mpr hsmall)
  have ho := Nat.odd_iff.mp (show Odd (x^3) from ox.pow)
  simp only [testCube,show 3*r^2-2 = x by omega,lo,hv,ho,and_self,if_true] at hh
  rw [h] at hh
  exact away_sound hy (by decide) hu hh

theorem odd_base (x e : ℕ) (he : e.Prime) (h : Odd (x^e)) : Odd x := by
  by_contra hh
  have hd : 2 ∣ x := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh)
  have hv := hd.trans (dvd_pow_self x he.ne_zero)
  rw [Nat.odd_iff] at h
  omega

theorem classify (x y d e : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (pd : d.Prime) (pe : e.Prime) (ox : Odd (x^d)) (oy : Odd (y^e))
    (lo : 121 < x^d) (hu : y^e ≤ 10^20) (h : x^d+8 = y^e) : False := by
  have xx := odd_base x d pd ox
  have yy := odd_base y e pe oy
  have hd := pd.two_le
  have he := pe.two_le
  rcases lt_trichotomy d e with l|l|l
  · by_cases h5 : 5 ≤ e
    · exact large x y d e hx hy pd pe l h5 (by omega) hu yy (.inr h)
    have h4 : e ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ pe)
    obtain rfl : e = 3 := by omega
    obtain rfl : d = 2 := by omega
    exact no_upper_cube y x xx h.symm
  · subst e
    have hxy : x < y := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle d
      omega
    have hsize : 8 < x^(d-1) := by
      by_contra! hle
      have h₁ := Nat.pow_le_pow_right (by omega : 0 < x) (by omega : d ≤ (d-1)*2)
      rw [pow_mul] at h₁
      have h₂ := Nat.pow_le_pow_left hle 2
      omega
    have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le (d-1)) hxy
    rw [Nat.succ_eq_add_one,Nat.mul_add, mul_one, ← pow_succ,← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)] at h₃
    omega
  · by_cases h5 : 5 ≤ d
    · exact large y x e d hy hx pe pd l h5 hu (by omega) xx (.inl h.symm)
    have h4 : d ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ pd)
    obtain rfl : d = 3 := by omega
    obtain rfl : e = 2 := by omega
    exact cube_case x y hy yy xx lo hu (by omega) h

open OMA.S_oeis_a387889

theorem prime_rep {n : ℕ} (h : PerfectPower n) : ∃ x d : ℕ, 2 ≤ x ∧ d.Prime ∧ n = x^d := by
  obtain ⟨b,e,hb,he,rfl⟩ := h
  obtain ⟨d,pd,hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  obtain ⟨l,hl⟩ := hd
  refine ⟨b^l,d,hb.trans (Nat.le_self_pow (by intro eq;rw [eq,mul_zero] at hl;omega) _),pd,?_⟩
  rw [← pow_mul,hl,mul_comm]

theorem finite_gap (s : ℕ) (hs : 121 < s) (hu : s+8 ≤ 10^20)
    (h : Odd s) (h' : Odd (s+8)) (hp : PerfectPower s) (hp' : PerfectPower (s+8)) : False := by
  obtain ⟨x,d,hx,pd,ex⟩ := prime_rep hp
  obtain ⟨y,e,hy,pe,ey⟩ := prime_rep hp'
  exact classify x y d e hx hy pd pe (ex ▸ h) (ey ▸ h') (by omega) (by omega) (by omega)

end GapEight

theorem OMA.solution : OMA.R_oeis_a387889_R1_H4_R1_H2_R1.H1 := GapEight.finite_gap
