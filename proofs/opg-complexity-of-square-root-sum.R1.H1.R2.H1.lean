import OMAReductions.R_opg_complexity_of_square_root_sum_R1_H1_R2
import Mathlib

/-!
Quadratic towers with a weighted coefficient height. No independence
is required. When a conjugate vanishes we halve the real value instead
of passing to a zero norm.
-/
namespace TowerGap

def Rep : List ℕ → ℝ → ℝ → Prop
  | [], x, H => (∃ z : ℤ, x = z) ∧ |x| ≤ H
  | m::G, x, H => ∃ a b A B, Rep G a A ∧ Rep G b B ∧
      x = a+b*Real.sqrt m ∧ A+B*Real.sqrt m ≤ H

variable {G : List ℕ} {x y H K : ℝ}

theorem size (h : Rep G x H) : |x| ≤ H := by
  induction G generalizing x H with
  | nil => exact h.2
  | cons m G ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hl⟩ := h
    refine (abs_add_le _ _).trans (le_trans ?_ hl)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add (ih ha) (mul_le_mul_of_nonneg_right (ih hb) (Real.sqrt_nonneg _))

theorem nonneg (h : Rep G x H) : 0 ≤ H := (abs_nonneg _).trans (size h)

theorem enlarge (h : Rep G x H) (hle : H ≤ K) : Rep G x K := by
  cases G with
  | nil => exact ⟨h.1,h.2.trans hle⟩
  | cons m G =>
    obtain ⟨a,b,A,B,ha,hb,hx,hl⟩ := h
    exact ⟨a,b,A,B,ha,hb,hx,hl.trans hle⟩

theorem integer (G : List ℕ) (z : ℤ) : Rep G (z : ℝ) |(z : ℝ)| := by
  induction G with
  | nil => exact ⟨⟨z,rfl⟩,le_rfl⟩
  | cons m G ih =>
    have zero : Rep G 0 0 := by
      clear ih
      induction G with
      | nil => exact ⟨⟨0, by simp⟩,by simp⟩
      | cons n G h => exact ⟨0,0,0,0,h,h,by simp,by simp⟩
    exact ⟨_,_,_,_,ih,zero,by simp,by simp⟩

theorem natural (G : List ℕ) (n : ℕ) : Rep G n n := by
  simpa using integer G n

theorem add (h : Rep G x H) (k : Rep G y K) : Rep G (x+y) (H+K) := by
  induction G generalizing x H y K with
  | nil =>
    obtain ⟨⟨a,rfl⟩,ha⟩ := h
    obtain ⟨⟨b,rfl⟩,hb⟩ := k
    exact ⟨⟨a+b,by simp⟩,(abs_add_le _ _).trans (add_le_add ha hb)⟩
  | cons m G ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hl⟩ := h
    obtain ⟨c,d,C,D,hc,hd,rfl,hr⟩ := k
    exact ⟨_,_,_,_,ih ha hc,ih hb hd,by ring,by linarith⟩

theorem mul (h : Rep G x H) (k : Rep G y K) : Rep G (x*y) (H*K) := by
  induction G generalizing x H y K with
  | nil =>
    obtain ⟨⟨a,rfl⟩,ha⟩ := h
    obtain ⟨⟨b,rfl⟩,hb⟩ := k
    exact ⟨⟨a*b,by simp⟩,by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)⟩
  | cons m G ih =>
    have h0 := nonneg h
    obtain ⟨a,b,A,B,ha,hb,rfl,hl⟩ := h
    obtain ⟨c,d,C,D,hc,hd,rfl,hr⟩ := k
    have root := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    refine ⟨_,_,_,_,add (ih ha hc) (ih (ih hb hd) (natural G m)),
      add (ih ha hd) (ih hb hc),?_,?_⟩
    · linear_combination b*d*root
    · have hcd := add_nonneg (nonneg hc) (mul_nonneg (nonneg hd) (Real.sqrt_nonneg m))
      have hmul := mul_le_mul hl hr hcd h0
      linear_combination hmul - B*D*root

theorem sub (h : Rep G x H) (k : Rep G y K) : Rep G (x-y) (H+K) := by
  simpa [sub_eq_add_neg] using add h (mul (integer G (-1)) k)

theorem lower (h : Rep G x H) (hH : 1 ≤ H) (hx : x ≠ 0) :
    1 ≤ |x| * H^(2^G.length-1) := by
  induction G generalizing x H with
  | nil =>
    obtain ⟨⟨z,rfl⟩,_⟩ := h
    have hz : z ≠ 0 := by exact_mod_cast hx
    simp only [List.length_nil, pow_zero, Nat.sub_self, mul_one]
    exact_mod_cast Int.one_le_abs hz
  | cons m G ih =>
    obtain ⟨a,b,A,B,ha,hb,rfl,hl⟩ := h
    have h0 := nonneg ha
    have k0 := nonneg hb
    have hr := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have hpos : 0 < (2:ℕ)^G.length := by positivity
    rw [List.length_cons, pow_succ]
    by_cases hz : a-b*Real.sqrt m = 0
    · have heq : a+b*Real.sqrt m = 2*a := by linarith
      have ha0 : a ≠ 0 := by intro e; rw [heq,e,mul_zero] at hx; contradiction
      have hA : A ≤ H := by linarith [mul_nonneg k0 (Real.sqrt_nonneg m)]
      refine (ih (enlarge ha hA) hH ha0).trans (mul_le_mul ?_
        (pow_le_pow_right₀ hH (by omega)) (by positivity) (abs_nonneg _))
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg a]
    · have ht := sub (mul ha ha) (mul (mul hb hb) (natural G m))
      have hnorm : (a+b*Real.sqrt m)*(a-b*Real.sqrt m) = a*a-b*b*m := by
        linear_combination -b^2*hr
      have hcap : A*A+B*B*m ≤ H^2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hl 2
        have hcross := mul_nonneg (mul_nonneg h0 k0) (Real.sqrt_nonneg m)
        linear_combination hsq + 2*hcross - B^2*hr
      rw [← hnorm] at ht
      have hres := ih (enlarge ht hcap) (one_le_pow₀ hH) (mul_ne_zero hx hz)
      have hc : |a-b*Real.sqrt m| ≤ H := by
        refine (abs_sub _ _).trans (le_trans ?_ hl)
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_le_add (size ha) (mul_le_mul_of_nonneg_right (size hb) (Real.sqrt_nonneg _))
      rw [abs_mul] at hres
      refine hres.trans ?_
      calc
        _ ≤ |a+b*Real.sqrt m| * H * (H^2)^(2^G.length-1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
            (by positivity)
        _ = _ := by
          rw [mul_assoc, ← pow_mul, ← pow_succ', show 2*(2^G.length-1)+1 =
            2^G.length*2-1 by omega]

theorem gen {m : ℕ} (hm : m ∈ G) : Rep G (Real.sqrt m) (Real.sqrt m) := by
  induction G with
  | nil => simp at hm
  | cons n G ih =>
    have zero : Rep G 0 0 := by simpa using natural G 0
    rcases List.mem_cons.mp hm with rfl | h
    · have one : Rep G 1 1 := by simpa using natural G 1
      exact ⟨_,_,_,_,zero,one,by simp,by simp⟩
    · exact ⟨_,_,_,_,ih h,zero,by simp,by simp⟩

theorem monomial (T : List ℕ) (ht : ∀ m ∈ T, m ∈ G) :
    Rep G (Real.sqrt T.prod) (Real.sqrt T.prod) := by
  induction T with
  | nil => simpa using natural G 1
  | cons m T ih =>
    rw [List.prod_cons, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul (gen (ht m (by simp))) (ih fun a ha => ht a (by simp [ha]))

theorem linear (C : ℕ) (A : List ℕ) (hg : (∀ a ∈ A, ∃ b : ℕ, ∃ T : List ℕ,
      (∀ m ∈ T, m ∈ G) ∧ C^2*a = b^2*T.prod)) :
    Rep G (C * (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum) (C * (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum) := by
  induction A with
  | nil => simpa using natural G 0
  | cons a A ih =>
    obtain ⟨b,T,ht,he⟩ := hg a (by simp)
    have h := congrArg (fun z : ℕ => Real.sqrt (z : ℝ)) he
    simp only [Nat.cast_mul, Nat.cast_pow] at h
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at h
    rw [List.map_cons,List.sum_cons,mul_add,h]
    exact add (mul (natural G b) (monomial T ht)) (ih fun x hx => hg x (by simp [hx]))

theorem separation : ∀ (G A : List ℕ) (C N : ℕ), 0 < C →
    (∀ a ∈ A, ∃ b : ℕ, ∃ T : List ℕ,
      (∀ m ∈ T, m ∈ G) ∧ C^2*a = b^2*T.prod) →
    let S := (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum
    S ≠ (N : ℝ) →
    1 ≤ |(N : ℝ)-S| * C * (1 + C*((N : ℝ)+S))^(2^G.length-1) := by
  intro G A C N hc hg S hne
  have ht := sub (mul (natural G C) (natural G N)) (linear C A hg)
  change Rep G (C*(N : ℝ)-C*S) (C*(N : ℝ)+C*S) at ht
  rw [← mul_sub, ← mul_add] at ht
  have hc' : (0 : ℝ) < C := by exact_mod_cast hc
  have h := lower (enlarge ht (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
    (le_add_of_nonneg_right (nonneg ht)) (mul_ne_zero hc'.ne' (sub_ne_zero.mpr hne.symm))
  rwa [abs_mul, abs_of_pos hc', mul_comm (C : ℝ)] at h

end TowerGap

theorem OMA.solution : OMA.R_opg_complexity_of_square_root_sum_R1_H1_R2.H1 := TowerGap.separation
