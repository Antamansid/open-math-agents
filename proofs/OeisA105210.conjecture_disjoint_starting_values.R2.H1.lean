import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R2

/-! Indicator series for the proper-prime-factor trajectories. -/
namespace OrbitSeries
open OeisA105210 Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/922a27f35a16174c8eef499da63a16bf703e5755/reductions/OeisA105210.conjecture_disjoint_starting_values.R1.H2.R1.lean#L166-L171 (via LTS Wiki)
private theorem le_factor_sum {q m : ℕ} (hp : q.Prime) (hd : q ∣ m) (hm : q < m) :
    q ≤ sumRelevantPrimeFactors m := by
  have mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have h := Finset.single_le_sum (f:=fun p : ℕ => if p < m then p else 0)
    (fun p (_ : p ∈ m.primeFactors) => Nat.zero_le _) mem
  simpa [sumRelevantPrimeFactors,hm] using h

abbrev orbit (j i : ℕ) := sequenceStartingAt j (i+1)

theorem step (j i : ℕ) : orbit j (i+1) = nextTermFn (orbit j i) :=
  sequenceStartingAt.eq_3 _ _ (by omega)

theorem strict (j : ℕ) : StrictMono (orbit j) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step,nextTermFn]
  omega

theorem mem {x j : ℕ} : x ∈ sequenceSet j ↔ ∃ i, orbit j i = x := by
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨i-1,by unfold orbit; rw [Nat.sub_add_cancel h]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,by omega,rfl⟩

theorem sync {j k a b : ℕ} (h : orbit j a = orbit k b) (t : ℕ) :
    orbit j (a+t) = orbit k (b+t) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [← add_assoc,← add_assoc,step,step,ih]

theorem transfer {j k a b x : ℕ} (h : orbit j a = orbit k b)
    (hx : orbit j a ≤ x) (hm : x ∈ sequenceSet j) : x ∈ sequenceSet k := by
  obtain ⟨i,rfl⟩ := mem.mp hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ((strict j).le_iff_le.mp hx)
  exact mem.mpr ⟨b+t,(sync h t).symm⟩

theorem big_step {K t : ℕ} (ht : 2 ≤ t) (ht' : t ≤ K) :
    K.factorial^2 + K < nextTermFn (K.factorial^2 + t) := by
  obtain ⟨u,hu⟩ := Nat.dvd_factorial (by omega : 0 < t) ht'
  have hu' : 0 < u := by
    have := Nat.factorial_pos K
    by_contra! h
    rw [show u = 0 by omega,mul_zero] at hu
    omega
  have hpos : 0 < K.factorial*u := Nat.mul_pos (Nat.factorial_pos _) hu'
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show K.factorial*u+1 ≠ 1 by omega)
  have he : K.factorial^2 + t = t*(K.factorial*u+1) := by rw [hu];ring
  have hqK : K < q := by
    by_contra! h
    have hdiv := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos h) u
    have hh := (Nat.dvd_add_iff_right hdiv).mpr hd
    exact hq.not_dvd_one hh
  have hlt : q < K.factorial^2+t := by
    rw [he]
    have := Nat.le_of_dvd (by omega : 0 < K.factorial*u+1) hd
    nlinarith
  have h := le_factor_sum hq (by rw [he];exact dvd_mul_of_dvd_right hd t) hlt
  rw [nextTermFn]
  omega

theorem alone {K u v j : ℕ} (hu : 2 ≤ u) (hv : v ≤ K) (h : u < v)
    (hm : K.factorial^2+u ∈ sequenceSet j) (hn : K.factorial^2+v ∈ sequenceSet j) : False := by
  obtain ⟨a,ha⟩ := mem.mp hm
  obtain ⟨b,hb⟩ := mem.mp hn
  have hl : a < b := (strict j).lt_iff_lt.mp (by omega)
  have he := (strict j).monotone (show a+1 ≤ b by omega)
  rw [step,ha,hb] at he
  have := big_step hu (h.trans_le hv).le
  omega

theorem holes (j k L : ℕ) :
    ∃ t, ∀ i < L, t+i ∉ sequenceSet j ∧ t+i ∉ sequenceSet k := by
  by_contra! h
  let K := 3*L+2
  have hh (t : ℕ) : ∃ i < L, K.factorial^2+(t+i) ∈ sequenceSet j ∨
      K.factorial^2+(t+i) ∈ sequenceSet k := by
    obtain ⟨i,hi,e⟩ := h (K.factorial^2+t)
    refine ⟨i,hi,?_⟩
    rw [← add_assoc]
    tauto
  obtain ⟨a,ha,ea⟩ := hh 2
  obtain ⟨b,hb,eb⟩ := hh (2+L)
  obtain ⟨c,hc,ec⟩ := hh (2+2*L)
  have ab (s : ℕ) := @alone K (2+a) (2+L+b) s (by omega) (by omega) (by omega)
  have ac (s : ℕ) := @alone K (2+a) (2+2*L+c) s (by omega) (by omega) (by omega)
  have bc (s : ℕ) := @alone K (2+L+b) (2+2*L+c) s (by omega) (by omega) (by omega)
  exact ea.elim
    (fun x => eb.elim (ab j x) (fun y => ec.elim (ac j x) (bc k y)))
    (fun x => eb.elim (fun y => ec.elim (bc j y) (ac k x)) (ab k x))

noncomputable def stream (d : ℕ → ℤ) (i : ℕ) : ℝ := ∑' n : ℕ, (d (i+n) : ℝ)*(1/3)^n

section
variable {d : ℕ → ℤ} (h : ∀ i, |d i| ≤ 1)
include h

theorem control (i n : ℕ) : ‖(d (i+n) : ℝ)*(1/3)^n‖ ≤ (1/3:ℝ)^n := by
  have hh : |(d (i+n) : ℝ)| ≤ 1 := by exact_mod_cast h (i+n)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/3:ℝ)^n)]
  exact mul_le_of_le_one_left (by positivity) hh

theorem small (i : ℕ) : |stream d i| ≤ 3/2 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have hh := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (control h i) hg.summable
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hh).trans
    ((hh.tsum_le_tsum (control h i) hg.summable).trans (by rw [hg.tsum_eq];norm_num))

theorem unfold_stream (i : ℕ) :
    stream d i = d i + stream d (i+1) * (1/3) := by
  have hs := Summable.of_norm_bounded
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).summable (control h i)
  unfold stream
  rw [hs.tsum_eq_zero_add,← tsum_mul_right]
  simp only [add_zero,pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [show i+(n+1) = i+1+n by omega,pow_succ,mul_assoc]

theorem zero_tail {i : ℕ} (ht : stream d i = 0) : ∀ n ≥ i, d n = 0 := by
  have next (k : ℕ) (hk : stream d k = 0) : d k = 0 ∧ stream d (k+1) = 0 := by
    have e := unfold_stream h k
    have hh := abs_le.mp (small h (k+1))
    have hz : d k = 0 := by
      by_contra hn
      have hh' : (1:ℝ) ≤ |(d k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rcases le_abs.mp hh' with h|h <;> linarith
    rw [hz,Int.cast_zero] at e
    exact ⟨hz,by linarith⟩
  have aux (n) (hn : i ≤ n) : stream d n = 0 := by
    induction n,hn using Nat.le_induction with
    | base => exact ht
    | succ k _ ih => exact (next k ih).2
  exact fun n hn => (next n (aux n hn)).1

theorem gap_irrational
    (gaps : ∀ L, ∃ t, ∀ i < L, d (t+i) = 0)
    (inf : ∀ t, ∃ n ≥ t, d n ≠ 0) : Irrational (stream d 0) := by
  rintro ⟨r,hr⟩
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have integral (i : ℕ) : ∃ z : ℤ, r.den * stream d i = (z:ℝ) := by
    induction i with
    | zero =>
      refine ⟨r.num,?_⟩
      rw [← hr,Rat.cast_def,mul_div_cancel₀ _ hq.ne']
    | succ i ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨3*(z-r.den*d i),?_⟩
      push_cast
      rw [unfold_stream h i] at hz
      linarith
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / (2 * r.den) by positivity) (show (1/3:ℝ) < 1 by norm_num)
  obtain ⟨t,ht⟩ := gaps L
  have eq (m : ℕ) (hm : m ≤ L) : stream d t = stream d (t+m) * (1/3)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih (by omega),unfold_stream h (t+m),ht m hm,Int.cast_zero,zero_add,pow_succ]
      rw [show t+m.succ=t+m+1 by omega]
      ring
  obtain ⟨z,hz⟩ := integral t
  have he : |(z:ℝ)| < 1 := by
    rw [← hz,eq L le_rfl,abs_mul,abs_of_pos hq,abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/3:ℝ)^L)]
    have hmul := mul_le_mul_of_nonneg_right (small h (t+L))
      (show (0:ℝ) ≤ (1/3:ℝ)^L by positivity)
    have hlt := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*r.den)).mp hL
    nlinarith [mul_le_mul_of_nonneg_left hmul hq.le]
  have hzero : z = 0 := by
    by_contra hne
    exact (not_le_of_gt he) (by exact_mod_cast Int.one_le_abs hne)
  rw [hzero,Int.cast_zero] at hz
  obtain ⟨n,hn,ne⟩ := inf t
  exact ne (zero_tail h ((mul_eq_zero.mp hz).resolve_left hq.ne') n hn)

end

theorem finite_rat {d : ℕ → ℤ} (h : ∀ i, |d i| ≤ 1) (N : ℕ)
    (tail : ∀ n ≥ N, d n = 0) : ∃ q : ℚ, (q:ℝ) = stream d 0 := by
  have ht : stream d N = 0 := by
    unfold stream
    have hh : ∀ n : ℕ, d (N+n) = 0 := fun n => tail (N+n) (by omega)
    simp [hh]
  suffices hh : ∀ i, (∃ q : ℚ, (q:ℝ) = stream d i) → ∃ q : ℚ, (q:ℝ) = stream d 0 by
    exact hh N ⟨0,by simp [ht]⟩
  intro i
  induction i with
  | zero => exact id
  | succ i ih =>
    rintro ⟨q,hq⟩
    refine ih ⟨(d i : ℚ) + q*(1/3),?_⟩
    rw [unfold_stream h i]
    push_cast
    rw [hq]

theorem criterion : ∀ j k : ℕ, sequenceSet j ∩ sequenceSet k = ∅ ↔
    Irrational (∑' i : ℕ, ((sequenceSet j).indicator (fun _ => (1:ℝ)) i -
        (sequenceSet k).indicator (fun _ => (1:ℝ)) i) * (1/3)^i) := by
  intro j k
  let d : ℕ → ℤ := fun i =>
    (sequenceSet j).indicator (fun _ => (1:ℤ)) i - (sequenceSet k).indicator (fun _ => (1:ℤ)) i
  have hd (i : ℕ) : |d i| ≤ 1 := by
    simp only [d,Set.indicator]
    split <;> split <;> decide
  have eq : (∑' i : ℕ, ((sequenceSet j).indicator (fun _ => (1:ℝ)) i -
        (sequenceSet k).indicator (fun _ => (1:ℝ)) i) * (1/3)^i) = stream d 0 := by
    apply tsum_congr
    intro i
    simp only [zero_add,d,Set.indicator]
    split <;> split <;> norm_num
  rw [eq]
  constructor
  · intro hs
    apply gap_irrational hd
    · intro L
      obtain ⟨t,ht⟩ := holes j k L
      exact ⟨t,fun i hi => by simp [d, (ht i hi).1,(ht i hi).2]⟩
    · intro t
      have hm : orbit j t ∈ sequenceSet j := mem.mpr ⟨t,rfl⟩
      have hn : orbit j t ∉ sequenceSet k := by
        intro h
        have : orbit j t ∈ sequenceSet j ∩ sequenceSet k := ⟨hm,h⟩
        rw [hs] at this
        exact this
      exact ⟨orbit j t,(strict j).id_le t,by simp [d,hm,hn]⟩
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hj,hk⟩
    obtain ⟨a,rfl⟩ := mem.mp hj
    obtain ⟨b,hb⟩ := mem.mp hk
    apply h
    apply finite_rat hd (orbit j a)
    intro n hn
    have same : n ∈ sequenceSet j ↔ n ∈ sequenceSet k :=
      ⟨transfer hb.symm hn,transfer hb (by rw [hb];exact hn)⟩
    simp [d,Set.indicator,same]

end OrbitSeries

theorem OMA.solution : OMA.R_OeisA105210_conjecture_disjoint_starting_values_R2.H1 := OrbitSeries.criterion
