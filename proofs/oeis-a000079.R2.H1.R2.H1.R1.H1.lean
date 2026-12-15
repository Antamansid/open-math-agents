import OMAReductions.R_oeis_a000079_R2_H1_R2_H1_R1

import Mathlib
/-! Fast inverse branches of the shortcut Collatz map. -/
namespace ReverseBranches
def S (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ccf30addef0e1526c0d5dd71ab2a4bd513d38c38/reductions/oeis-a000079.R2.H1.R2.lean#L11-L35 (via LTS Wiki)
-- Credit: @nixhound
section
variable (step : ℕ → ℕ)
private theorem shortcut_translate
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (x r : ℕ) :
    step (2 * x + r) = (if r % 2 = 0 then x else 3 * x) + step r := by
  rw [step_eval (2*x+r), step_eval r]
  rw [show (2 * x + r) % 2 = r % 2 by omega]
  split_ifs <;> omega


private theorem oddblock_affine
    (step_eval : ∀ n : ℕ, step n = if n % 2 = 0 then n / 2 else (3*n+1)/2)
    (d r : ℕ) :
    ∃ c : ℕ, ∀ q : ℕ, step^[d] (2^d*q+r) = c*q + step^[d] r := by
  induction d generalizing r with
  | zero => exact ⟨1, fun q => by simp⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (step r)
    by_cases hr : r%2=0
    · refine ⟨c,fun q => ?_⟩
      rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply, shortcut_translate step step_eval,
        if_pos hr, hc, Function.iterate_succ_apply]
    · refine ⟨3*c,fun q => ?_⟩
      rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply, shortcut_translate step step_eval, if_neg hr,
        show 3*(2^d*q) = 2^d*(3*q) by ring, hc, Function.iterate_succ_apply]
      ring

end
theorem bounded : ∀ n i c d w v : ℕ, (n%9=7 ∨ n%27=4) → n = 1+3^d*v → i ≠ 0 →
    3^i*w = 1+2^c*(1+4^d*v) → 2^i*2^c*4^d ≤ 3^i*3^d →
    d ≤ 1 ∧ c ≤ i ∧ i ≤ Nat.log 2 (n+1) := by
  intro n i c d w v h hn hi eq size
  have hd : d ≤ 1 := by
    by_contra! hbig
    have : 9 ∣ 3^d*v := dvd_mul_of_dvd_left (pow_dvd_pow 3 hbig) v
    omega
  have hc : c ≤ i := by
    have h3 := Nat.pow_le_pow_left (by decide : 3 ≤ 4) i
    have h4 := Nat.pow_le_pow_left (by decide : 3 ≤ 4) d
    have h5 := size.trans (Nat.mul_le_mul h3 h4)
    have h6 := Nat.le_of_mul_le_mul_right h5 (by positivity)
    rw [show (4:ℕ)^i=2^i*2^i by rw [←mul_pow];norm_num] at h6
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_left h6 (by positivity))
  have p : 0 < w := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at eq; omega)
  have hlo : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
  have hmid : 2^i*2^c ≤ 3^i := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) d)).trans size) (by positivity)
  have htop : 3^i*2^i ≤ 3^i*(n+1) := by
    calc
      _ ≤ 2^i*(3^i*w) := by rw [mul_comm (3^i)]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ p)
      _ = 2^i+2^i*2^c+2^i*2^c*4^d*v := by rw [eq];ring
      _ ≤ 3^i+3^i+3^i*3^d*v :=
        Nat.add_le_add (Nat.add_le_add hlo hmid) (Nat.mul_le_mul_right _ size)
      _ = _ := by rw [hn];ring
  exact ⟨hd,hc,Nat.le_log_of_pow_le (by decide) (Nat.le_of_mul_le_mul_left htop (by positivity))⟩
def certs : List (ℕ × ℕ × ℕ × ℕ) := [
  (2392,6561,2239,11),
  (205,6561,191,11),
  (4135,6561,3871,11),
  (1948,6561,1823,11),
  (40750,59049,33919,14),
  (1384,59049,1151,14),
  (18376,59049,15295,14),
  (38059,59049,31679,14),
  (43864,59049,36511,14),
  (4498,59049,3743,14),
  (23047,59049,19183,14),
  (42730,59049,35567,14),
  (21346,59049,17767,14),
  (41029,59049,34151,14),
  (26680,59049,22207,14),
  (46363,59049,38591,14),
  (52168,59049,43423,14),
  (12802,59049,10655,14),
  (31351,59049,26095,14),
  (51034,59049,42479,14),
  (29650,59049,24679,14),
  (49333,59049,41063,14),
  (247729,531441,183295,17),
  (70582,531441,52223,17),
  (141856,531441,104959,17),
  (496150,531441,367103,17),
  (248767,531441,184063,17),
  (71620,531441,52991,17),
  (143413,531441,106111,17),
  (497707,531441,368255,17),
  (516823,531441,382399,17),
  (339676,531441,251327,17),
  (14056,531441,10399,17),
  (368350,531441,272543,17),
  (57067,531441,42223,17),
  (411361,531441,304367,17),
  (144970,531441,107263,17),
  (499264,531441,369407,17),
  (39616,531441,29311,17),
  (393910,531441,291455,17),
  (413026,531441,305599,17),
  (235879,531441,174527,17),
  (441700,531441,326815,17),
  (264553,531441,195743,17),
  (484711,531441,358639,17),
  (307564,531441,227567,17),
  (283507,531441,209767,17),
  (106360,531441,78695,17),
  (253438,531441,187519,17),
  (76291,531441,56447,17),
  (95407,531441,70591,17),
  (449701,531441,332735,17),
  (124081,531441,91807,17),
  (478375,531441,353951,17),
  (167092,531441,123631,17),
  (521386,531441,385775,17),
  (497329,531441,367975,17),
  (320182,531441,236903,17),
  (416140,531441,307903,17),
  (238993,531441,176831,17),
  (444814,531441,329119,17),
  (267667,531441,198047,17),
  (487825,531441,360943,17),
  (310678,531441,229871,17),
  (286621,531441,212071,17),
  (109474,531441,80999,17),
  (128752,531441,95263,17),
  (483046,531441,357407,17),
  (171763,531441,127087,17),
  (526057,531441,389231,17),
  (502000,531441,371431,17),
  (324853,531441,240359,17),
  (229111,531441,169519,17),
  (51964,531441,38447,17),
  (27907,531441,20647,17),
  (382201,531441,282791,17),
  (257071,531441,190207,17),
  (79924,531441,59135,17),
  (151717,531441,112255,17),
  (506011,531441,374399,17),
  (525127,531441,388543,17),
  (347980,531441,257471,17),
  (22360,531441,16543,17),
  (376654,531441,278687,17),
  (65371,531441,48367,17),
  (419665,531441,310511,17),
  (261742,531441,193663,17),
  (84595,531441,62591,17),
  (103711,531441,76735,17),
  (458005,531441,338879,17),
  (132385,531441,97951,17),
  (486679,531441,360095,17),
  (175396,531441,129775,17),
  (529690,531441,391919,17),
  (505633,531441,374119,17),
  (328486,531441,243047,17),
  (424444,531441,314047,17),
  (247297,531441,182975,17),
  (453118,531441,335263,17),
  (275971,531441,204191,17),
  (496129,531441,367087,17),
  (318982,531441,236015,17),
  (294925,531441,218215,17),
  (117778,531441,87143,17),
  (137056,531441,101407,17),
  (491350,531441,363551,17),
  (180067,531441,133231,17),
  (2920,531441,2159,17),
  (510304,531441,377575,17),
  (333157,531441,246503,17),
  (237415,531441,175663,17),
  (60268,531441,44591,17),
  (36211,531441,26791,17),
  (390505,531441,288935,17)]

def valid (h : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (r,b,m,l) := h
  decide (0 < m ∧ m < r ∧ m%3 ≠ 0 ∧ l ≤ 17 ∧ 3*2^l ≤ b ∧
    S^[l] m = r ∧ S^[l] (m+3*2^l) = r+b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok : certs.all valid = true := by decide +kernel

theorem lift (r b m l n : ℕ) (hv : valid (r,b,m,l) = true) (hn : n%b=r) :
    ∃ x j : ℕ, 0 < x ∧ x < n ∧ x%3 ≠ 0 ∧ j ≤ 17 ∧ S^[j] x = n := by
  simp only [valid,decide_eq_true_eq] at hv
  obtain ⟨pos,lt,nz,le,coef,h0,h1⟩ := hv
  obtain ⟨c,hc⟩ := oddblock_affine S (fun _ => rfl) l m
  have eq := hc 3
  rw [h0,mul_comm (2^l),add_comm _ m,h1] at eq
  have sl : c*3=b := by omega
  let t := n/b
  have he : b*t+r=n := by rw [← hn];exact Nat.div_add_mod _ _
  have low := Nat.mul_le_mul_right t coef
  refine ⟨m+3*2^l*t,l,by omega,by omega,?_,le,?_⟩
  · rw [mul_assoc];omega
  · rw [show m+3*2^l*t = 2^l*(3*t)+m by ring,hc,h0,← mul_assoc,sl,he]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group0 : ([205,1948,2392,4135] : List ℕ).all (fun r => certs.any (fun t => t.1 == r && t.2.1 == 6561)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group1 : ([1384,4498,12802,18376,21346,23047,26680,29650,31351,38059,40750,41029,42730,43864,46363,49333,51034,52168] : List ℕ).all (fun r => certs.any (fun t => t.1 == r && t.2.1 == 59049)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem group2 : ([2920,14056,22360,27907,36211,39616,51964,57067,60268,65371,70582,71620,76291,79924,84595,95407,103711,106360,109474,117778,124081,128752,132385,137056,141856,143413,144970,151717,167092,171763,175396,180067,229111,235879,237415,238993,247297,247729,248767,253438,257071,261742,264553,267667,275971,283507,286621,294925,307564,310678,318982,320182,324853,328486,333157,339676,347980,368350,376654,382201,390505,393910,411361,413026,416140,419665,424444,441700,444814,449701,453118,458005,478375,483046,484711,486679,487825,491350,496129,496150,497329,497707,499264,502000,505633,506011,510304,516823,521386,525127,526057,529690] : List ℕ).all (fun r => certs.any (fun t => t.1 == r && t.2.1 == 531441)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fromGroup (R : List ℕ) (b n : ℕ)
    (hg : R.all (fun r => certs.any (fun t => t.1 == r && t.2.1 == b)) = true)
    (h : n%b ∈ R) :
    ∃ x l : ℕ, 0 < x ∧ x < n ∧ x%3 ≠ 0 ∧ l ≤ 17 ∧ S^[l] x = n := by
  have hex := List.all_eq_true.mp hg _ h
  obtain ⟨⟨r,c,m,l⟩,ht,hb⟩ := List.any_eq_true.mp hex
  simp only [Bool.and_eq_true,beq_iff_eq] at hb
  have hv := List.all_eq_true.mp ok _ ht
  exact lift r c m l n hv (by rw [hb.2,hb.1])

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem families : let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2
  ∀ n : ℕ, (n % 6561 ∈ ([205,1948,2392,4135] : List ℕ) ∨
    n % 59049 ∈ ([1384,4498,12802,18376,21346,23047,26680,29650,31351,38059,40750,41029,42730,43864,46363,49333,51034,52168] : List ℕ) ∨
    n % 531441 ∈ ([2920,14056,22360,27907,36211,39616,51964,57067,60268,65371,70582,71620,76291,79924,84595,95407,103711,106360,109474,117778,124081,128752,132385,137056,141856,143413,144970,151717,167092,171763,175396,180067,229111,235879,237415,238993,247297,247729,248767,253438,257071,261742,264553,267667,275971,283507,286621,294925,307564,310678,318982,320182,324853,328486,333157,339676,347980,368350,376654,382201,390505,393910,411361,413026,416140,419665,424444,441700,444814,449701,453118,458005,478375,483046,484711,486679,487825,491350,496129,496150,497329,497707,499264,502000,505633,506011,510304,516823,521386,525127,526057,529690] : List ℕ)) →
    ∃ m l : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ l ≤ 17 ∧ step^[l] m = n := by
  dsimp only
  intro n h
  rcases h with ha|hb|hc
  · exact fromGroup _ _ n group0 ha
  · exact fromGroup _ _ n group1 hb
  · exact fromGroup _ _ n group2 hc
end ReverseBranches

theorem OMA.solution : OMA.R_oeis_a000079_R2_H1_R2_H1_R1.H1 := ReverseBranches.families
