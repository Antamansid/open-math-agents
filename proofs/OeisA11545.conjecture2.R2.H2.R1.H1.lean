import OMAReductions.R_OeisA11545_conjecture2_R2_H2_R1
import Mathlib

/-! Certified one-sided separation of pi from decimal grids. -/
namespace DecimalWall
open Real Filter Finset
open scoped Topology

def den (a i : ℕ) := a^(2*i+1)*(2*i+1)

def pack (S a : ℕ) : ℕ → ℕ → ℕ
  | 0,i => S / den a i
  | l+1,i => pack S a l i + pack S a l (i+2*2^l)

theorem pack_eq (S a l i : ℕ) :
    pack S a l i = ∑ j ∈ range (2^l), S / den a (i+2*j) := by
  induction l generalizing i with
  | zero => simp [pack]
  | succ l ih =>
    rw [pack,ih,ih,pow_succ,mul_two,sum_range_add]
    simp only [mul_add,add_assoc]

noncomputable def term (a i : ℕ) : ℝ := ((a:ℝ)⁻¹)^(2*i+1)/(2*(i:ℝ)+1)

theorem rounded (S a i : ℕ) (ha : 1 < a) :
    (↑(S/den a i) : ℝ) ≤ S * term a i ∧ S * term a i ≤ (↑(S/den a i) : ℝ) + 1 := by
  have pos : 0 < den a i := by unfold den; positivity
  have e : (S:ℝ) * term a i = (S:ℝ)/(den a i:ℝ) := by
    unfold term den
    push_cast
    rw [inv_pow]
    field_simp
  rw [e]
  refine ⟨Nat.cast_div_le,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (den a i:ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ S pos).le

theorem series (a : ℕ) (ha : 1 < a) (k : ℕ) :
    let T := ∑ j ∈ range k, (term a (2*j) - term a (1+2*j))
    T ≤ arctan ((a:ℝ)⁻¹) ∧ arctan ((a:ℝ)⁻¹) ≤ T + term a (2*k) := by
  have big : 1 < (a:ℝ) := by exact_mod_cast ha
  have lt : (a:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ big
  have anti : Antitone (term a) := by
    intro i j ij
    unfold term
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) lt.le
      (show 2*i+1 ≤ 2*j+1 by omega)) (by positivity)
    gcongr
  have sum : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * term a i)
      atTop (𝓝 (arctan ((a:ℝ)⁻¹))) := by
    have := (Real.hasSum_arctan (x := (a:ℝ)⁻¹)
      (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; exact lt)).tendsto_sum_nat
    simpa only [term,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_div_assoc] using this
  have split (t : ℕ) : (∑ i ∈ range (2*t), (-1:ℝ)^i * term a i) =
      ∑ j ∈ range t, (term a (2*j) - term a (1+2*j)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,pow_succ,pow_mul]
      norm_num [add_comm 1 (2*t)]
      ring
  have u := anti.alternating_series_le_tendsto sum k
  have v := anti.tendsto_le_alternating_series sum k
  rw [split] at u
  rw [sum_range_succ,split,pow_mul,neg_one_sq,one_pow,one_mul] at v
  exact ⟨u,v⟩

theorem row (S a l i : ℕ) (ha : 1 < a) :
    (↑(pack S a l i):ℝ) ≤ S * ∑ j ∈ range (2^l), term a (i+2*j) ∧
    (S:ℝ) * (∑ j ∈ range (2^l), term a (i+2*j)) ≤ (pack S a l i:ℝ) + 2^l := by
  rw [pack_eq,Nat.cast_sum,mul_sum]
  refine ⟨sum_le_sum (fun j _ => (rounded S a (i+2*j) ha).1),?_⟩
  have t := sum_le_sum (s:=range (2^l)) (fun j _ => (rounded S a (i+2*j) ha).2)
  simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,
    Nat.cast_ofNat] using t

theorem atan_bound (S a l : ℕ) (ha : 1 < a) (tail : S < den a (2*2^l)) :
    let V := (↑(pack S a l 0):ℝ) - ↑(pack S a l 1)
    |(S:ℝ)*arctan ((a:ℝ)⁻¹) - V| ≤ 2^l+1 := by
  have e := row S a l 0 ha
  simp only [zero_add] at e
  have o := row S a l 1 ha
  have ⟨lo,hi⟩ := series a ha (2^l)
  have f := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) S)
  have g := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) S)
  rw [sum_sub_distrib,mul_sub] at f
  rw [sum_sub_distrib,mul_add,mul_sub] at g
  have err := (rounded S a (2*2^l) ha).2
  rw [Nat.div_eq_of_lt tail,Nat.cast_zero] at err
  dsimp only
  rw [abs_le]
  constructor <;> linarith

def center (S l k : ℕ) :=
  (16*pack S 5 l 0+4*pack S 239 k 1) - (16*pack S 5 l 1+4*pack S 239 k 0)

def err (l k : ℕ) := 16*(2^l+1)+4*(2^k+1)

theorem enclose (S l k : ℕ) (t : S < den 5 (2*2^l)) (v : S < den 239 (2*2^k)) :
    |(S:ℝ)*π - ↑(center S l k)| ≤ ↑(err l k) := by
  have b := atan_bound S 5 l (by decide) t
  have c := atan_bound S 239 k (by decide) v
  have m := congrArg (fun x : ℝ => S*x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  dsimp only at b c m
  rw [abs_le] at b c
  push_cast at b c
  unfold center err
  by_cases le : 16*pack S 5 l 1+4*pack S 239 k 0 ≤ 16*pack S 5 l 0+4*pack S 239 k 1
  · rw [Nat.cast_sub le,abs_le]
    push_cast
    constructor <;> linarith
  · have neg : ((16*pack S 5 l 0+4*pack S 239 k 1:ℕ):ℝ) <
        ((16*pack S 5 l 1+4*pack S 239 k 0:ℕ):ℝ) := by exact_mod_cast lt_of_not_ge le
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity)]
    push_cast at neg ⊢
    linarith

def test (S V E a b : ℕ) : Bool :=
  let T := S / 10^b
  decide (0 < S ∧ 10^b*T=S ∧ E ≤ V%T ∧
    11*S + 10*(V%T+E)*(10^a)^2 ≤ 10*T*(10^a)^2)

theorem grid (S V E a b : ℕ) (bound : |(S:ℝ)*π - V| ≤ E) (ok : test S V E a b)
    (n : ℕ) (lo : a ≤ n) (hi : n ≤ b) (r : ℚ) (hd : r.den ∣ 10^n) (hr : π < (r:ℝ)) :
    (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r:ℝ) - π := by
  let T := S / 10^b
  unfold test at ok
  obtain ⟨pos,eq,rem,sep⟩ := of_decide_eq_true ok
  change 10^b*T=S at eq
  change E ≤ V%T at rem
  change 11*S+10*(V%T+E)*(10^a)^2 ≤ 10*T*(10^a)^2 at sep
  have sp : 0 < (S:ℝ) := by exact_mod_cast pos
  obtain ⟨m,hm⟩ := dvd_trans hd (pow_dvd_pow (10:ℕ) hi)
  have nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr (Rat.cast_nonneg (K:=ℝ) |>.mp
    (le_trans Real.pi_pos.le hr.le))
  let u := r.num.toNat*m
  have cast : (S:ℝ)*r = ↑(u*T) := by
    have d : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
    have z : (r.num.toNat:ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg nonneg
    rw [← eq,hm,Rat.cast_def]
    unfold u
    push_cast
    rw [z]
    field_simp
  have hh : T*(V/T)+V%T = V := Nat.div_add_mod V T
  have bot : T*(V/T)+E ≤ V := by omega
  have bot' : (T:ℝ)*(V/T:ℕ)+E ≤ V := by exact_mod_cast bot
  rw [abs_le] at bound
  have strict : (S:ℝ)*π < ↑(u*T) := by rw [← cast]; exact mul_lt_mul_of_pos_left hr sp
  have depth : T*(V/T) < u*T := by
    exact_mod_cast (show (T:ℝ)*(V/T:ℕ) < ((u*T:ℕ):ℝ) by linarith)
  have z : V/T < u := by
    rw [mul_comm T] at depth
    exact lt_of_not_ge (fun h => depth.not_ge (Nat.mul_le_mul_right T h))
  have agg : V+T ≤ u*T+V%T := by
    have := Nat.mul_le_mul_right T (show V/T+1 ≤ u from z)
    rw [add_mul,one_mul,mul_comm (V/T)] at this
    omega
  have aa : (V:ℝ)+T ≤ ((u*T:ℕ):ℝ)+↑(V%T) := by exact_mod_cast agg
  have ss : 11*(S:ℝ)+10*((V%T:ℕ)+ (E:ℝ))*((10:ℝ)^a)^2 ≤ 10*T*((10:ℝ)^a)^2 := by
    exact_mod_cast sep
  have diff : (T:ℝ)-((V%T:ℕ)+(E:ℝ)) ≤ S*((r:ℝ)-π) := by
    rw [mul_sub,cast]
    linarith
  have mon : ((10:ℝ)^a)^2 ≤ ((10:ℝ)^n)^2 := by gcongr; norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ sp
  have u₁ := mul_le_mul_of_nonneg_right diff (sq_nonneg ((10:ℝ)^a))
  have u₂ := mul_le_mul_of_nonneg_left mon (show 0 ≤ (S:ℝ)*((r:ℝ)-π) from
    mul_nonneg sp.le (sub_nonneg.mpr hr.le))
  linarith

def checkBlocks (S V E : ℕ) : ℕ → Bool
  | 0 => test S V E 1 1
  | j+1 => checkBlocks S V E j && test S V E (2^j+1) (2^(j+1))

theorem allBlocks (S V E j : ℕ) (bound : |(S:ℝ)*π - V| ≤ E)
    (ok : checkBlocks S V E j = true) (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ 2^j) (r : ℚ)
    (hd : r.den ∣ 10^n) (hr : π < (r:ℝ)) :
    (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r:ℝ) - π := by
  induction j with
  | zero => exact grid S V E 1 1 bound ok n hp hn r hd hr
  | succ j ih =>
    rw [checkBlocks,Bool.and_eq_true] at ok
    by_cases h : n ≤ 2^j
    · exact ih ok.1 h
    · exact grid S V E _ _ bound ok.2 n (by omega) hn r hd hr

def scale : ℕ := 10^32788

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 10000 in
theorem checks : checkBlocks scale (center scale 14 12) (err 14 12) 15 = true := by
  decide +kernel

theorem finite (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ 32768) (r : ℚ)
    (hd : r.den ∣ 10^n) (hr : π < (r:ℝ)) :
    (11 / 10 : ℝ) / ((10 : ℝ)^n)^2 ≤ (r:ℝ) - π := by
  have t : scale < den 5 (2*2^14) := by decide +kernel
  have v : scale < den 239 (2*2^12) := by decide +kernel
  exact allBlocks scale _ _ 15 (enclose scale 14 12 t v) checks n hp hn r hd hr

end DecimalWall

theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R2_H2_R1.H1 := by
  exact DecimalWall.finite

