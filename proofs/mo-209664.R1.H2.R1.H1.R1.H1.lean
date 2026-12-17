import OMAReductions.R_mo_209664_R1_H2_R1_H1_R1

/-! Rational point form of Furstenberg's topological two-multiplier theorem.
For a nonempty closed integer-periodic set without rational points, close
dilations give every small positive difference. Passing to powers fixing
the grid modulo one allows iteration inside intersections of translates. -/

open Set Filter Topology

namespace DilationOrbit

theorem close_pair {a b : ℝ} (f : ℕ → ℝ) (hf : Function.Injective f)
    (hb : ∀ i, f i ∈ Icc a b) {ε : ℝ} (he : 0 < ε) :
    ∃ i j, f i < f j ∧ f j - f i < ε := by
  obtain ⟨x, _, φ, hφ, h⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨N,hn⟩ := Metric.tendsto_atTop.mp h (ε/2) (by linarith)
  have h1 := hn N le_rfl
  have h2 := hn (N+1) (by omega)
  simp only [Function.comp_apply, Real.dist_eq, abs_lt] at h1 h2
  rcases (hf.ne (hφ (Nat.lt_succ_self N)).ne).lt_or_gt with hl|hl
  · exact ⟨_,_,hl,by linarith⟩
  · exact ⟨_,_,hl,by linarith⟩

theorem iterate_mul {K : Set ℝ} {a : ℝ} (h : ∀ x ∈ K, a*x ∈ K)
    (i : ℕ) {x : ℝ} (hx : x ∈ K) : a^i*x ∈ K := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ', mul_assoc]; exact h _ ih

theorem close_scales {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {K : Set ℝ} (hA : ∀ x ∈ K, (a:ℝ)*x ∈ K) (hB : ∀ x ∈ K, (b:ℝ)*x ∈ K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A B : ℝ, 1 < A ∧ A < B ∧ B < (1+ε)*A ∧
      (∀ x ∈ K, A*x ∈ K) ∧ (∀ x ∈ K, B*x ∈ K) := by
  let m := fun i : ℕ => Nat.log a (b^(i+1))
  let f := fun i : ℕ => (b:ℝ)^(i+1) / (a:ℝ)^(m i)
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have pa : 0 < (a:ℝ) := by linarith
  have pb : 0 < (b:ℝ) := by linarith
  have hf (i) : f i ∈ Icc 1 (a:ℝ) := by
    have d : 0 < (a:ℝ)^(m i) := by positivity
    constructor
    · apply (one_le_div d).mpr
      exact_mod_cast Nat.pow_log_le_self a (pow_ne_zero (i+1) (by omega : b ≠ 0))
    · apply (div_le_iff₀ d).mpr
      rw [← pow_succ']
      exact_mod_cast (Nat.lt_pow_succ_log_self ha (b^(i+1))).le
  have sep (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro eq
    have h := (div_eq_div_iff (by positivity : (a:ℝ)^(m i) ≠ 0)
      (by positivity : (a:ℝ)^(m j) ≠ 0)).mp eq
    have e : b^(i+1) * a^(m j) = b^(j+1) * a^(m i) := by exact_mod_cast h
    obtain ⟨k,hk⟩ : ∃ k, j+1 = i+1+(k+1) := ⟨j-i-1, by omega⟩
    rw [hk,pow_add b (i+1) (k+1), mul_assoc] at e
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b^(i+1)) e
    have hd : b ∣ a^(m j) := by rw [h',pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have := (hc.symm.pow_right (m j)).eq_one_of_dvd hd
    omega
  have hi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (sep i j hl h).elim
    · exact hl
    · exact (sep j i hl h.symm).elim
  obtain ⟨i,j,hij,he'⟩ := close_pair f hi hf he
  let D := (a:ℝ)^(m i)*(a:ℝ)^(m j)
  have hd : 0 < D := by unfold D; positivity
  have hA' : f i*D = (b:ℝ)^(i+1)*a^(m j) := by unfold f D; field_simp
  have hB' : f j*D = (b:ℝ)^(j+1)*a^(m i) := by unfold f D; field_simp
  refine ⟨f i*D, f j*D, ?_, mul_lt_mul_of_pos_right hij hd, ?_, ?_, ?_⟩
  · rw [hA']
    exact one_lt_mul_of_lt_of_le (one_lt_pow₀ hb' (by omega)) (one_le_pow₀ ha'.le)
  · rw [← mul_assoc (1+ε) (f i) D]
    apply mul_lt_mul_of_pos_right _ hd
    nlinarith [(hf i).1]
  · intro x hx
    rw [hA', mul_assoc]
    exact iterate_mul hB _ (iterate_mul hA _ hx)
  · intro x hx
    rw [hB', mul_assoc]
    exact iterate_mul hB _ (iterate_mul hA _ hx)

theorem jump {K : Set ℝ} {A B t : ℝ} (ha : 1 < A) (hab : A < B)
    (hA : ∀ x ∈ K, A*x ∈ K) (hB : ∀ x ∈ K, B*x ∈ K)
    (k : ℕ) {d : ℝ} (hd : d ∈ K) (hp : 0 < d)
    (hl : A^k*d ≤ t) (hr : t < B^k*d) : ∃ w ∈ K, w ≤ t ∧ A*t < B*w := by
  have ha' : 0 < A := by linarith
  have hb' : 0 < B := by linarith
  induction k generalizing d with
  | zero => simp only [pow_zero,one_mul] at hl hr; linarith
  | succ k ih =>
    rw [pow_succ, mul_assoc] at hl hr
    by_cases h : A^k*(B*d) ≤ t
    · exact ih (hB d hd) (by positivity) h hr
    refine ⟨_,iterate_mul hA k (hA d hd),hl,?_⟩
    calc
      A*t < A*(A^k*(B*d)) := mul_lt_mul_of_pos_left (lt_of_not_ge h) ha'
      _ = B*(A^k*(A*d)) := by ring

theorem hit {K : Set ℝ} {A B : ℝ} (ha : 1 < A) (hab : A < B)
    (hA : ∀ x ∈ K, A*x ∈ K) (hB : ∀ x ∈ K, B*x ∈ K)
    (small : ∀ ε : ℝ, 0 < ε → ∃ d ∈ K, 0 < d ∧ d < ε)
    {t : ℝ} (ht : 0 < t) : ∃ w ∈ K, w ≤ t ∧ A*t < B*w := by
  have pa : 0 < A := by linarith
  have pb : 0 < B := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A ((one_lt_div pa).mpr hab)
  obtain ⟨d,hd,hp,hlt⟩ := small (t/A^k) (by positivity)
  have he := (lt_div_iff₀ (by positivity : 0 < A^k)).mp hlt
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div (by positivity : 0 < d*A^k)).mpr he.le) ha
  have hl := (le_div_iff₀ (by positivity : 0 < d*A^k)).mp hj
  have hr := (div_lt_iff₀ (by positivity : 0 < d*A^k)).mp hj'
  rw [div_pow] at hk
  have hx := (lt_div_iff₀ (by positivity : 0 < A^k)).mp hk
  apply jump ha hab hA hB k (iterate_mul hA j hd) (by positivity)
  · rwa [show A^k*(A^j*d)=A^j*(d*A^k) by ring]
  · apply hr.trans
    rw [pow_succ]
    calc
      _ = A * A^k * (A^j*d) := by ring
      _ < B^k * (A^j*d) := mul_lt_mul_of_pos_right hx (by positivity)

theorem small_jump {a : ℕ} (ha : 1 < a) {K : Set ℝ}
    (ht : ∀ x ∈ K, ∀ z : ℤ, x-z ∈ K)
    (hA : ∀ x ∈ K, (a : ℝ)*x ∈ K) {x : ℝ} (hx : x ∈ K) (hi : Irrational x)
    {ε : ℝ} (he : 0 < ε) : ∃ d ∈ {r | ∃ u ∈ K, ∃ v ∈ K, u-v=r}, 0 < d ∧ d < ε := by
  let f := fun i : ℕ => Int.fract ((a:ℝ)^i*x)
  have hf (i) : f i ∈ Icc 0 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hm (i) : f i ∈ K := ht _ (iterate_mul hA i hx) _
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hn
    have ne : (a:ℤ)^i - (a:ℤ)^j ≠ 0 :=
      sub_ne_zero.mpr ((pow_right_strictMono₀ (by exact_mod_cast ha : (1:ℤ)<a)).injective.ne hn)
    apply hi.ne_rational (⌊(a:ℝ)^i*x⌋ - ⌊(a:ℝ)^j*x⌋) ((a:ℤ)^i - (a:ℤ)^j)
    apply (eq_div_iff (by exact_mod_cast ne)).mpr
    push_cast
    unfold f Int.fract at h
    linarith
  obtain ⟨i,j,hij,he'⟩ := close_pair f hinj hf he
  exact ⟨_, ⟨_,hm j,_,hm i,rfl⟩,sub_pos.mpr hij,he'⟩

theorem difference {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {K : Set ℝ} (hK : IsClosed K)
    (ht : ∀ x ∈ K, ∀ z : ℤ, x-z ∈ K)
    (hA : ∀ x ∈ K, (a : ℝ)*x ∈ K) (hB : ∀ x ∈ K, (b : ℝ)*x ∈ K)
    {x : ℝ} (hx : x ∈ K) (hi : Irrational x)
    {t : ℝ} (hp : 0 < t) (hl : t ≤ 1) : ∃ v ∈ K, v+t ∈ K := by
  let D : Set ℝ := {r | ∃ u ∈ K, ∃ v ∈ K, u-v=r}
  let C := Icc (0:ℝ) 2 ∩ K
  let f := fun z : ℝ × ℝ => z.1-z.2
  have hC : IsCompact C := isCompact_Icc.inter_right hK
  have hF : IsClosed (f '' (C ×ˢ C)) :=
    ((hC.prod hC).image (by unfold f; fun_prop)).isClosed
  have mul {m : ℝ} (hm : ∀ y ∈ K, m*y ∈ K) : ∀ y ∈ D, m*y ∈ D := by
    rintro y ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,hm u hu,_,hm v hv,(mul_sub m u v).symm⟩
  have h : t ∈ closure (f '' (C ×ˢ C)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨A,B,h1,h2,h3,h4,h5⟩ := close_scales ha hb hc (mul hA) (mul hB) he
    obtain ⟨w,⟨u,hu,v,hv,heq⟩,hw,hh⟩ := hit h1 h2 h4 h5
      (fun _ h => small_jump ha ht hA hx hi h) hp
    have hw' : 0 < w := pos_of_mul_pos_right
      ((mul_pos (by linarith : 0 < A) hp).trans hh) (by linarith)
    have gap : t < (1+ε)*w := by
      apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ A)
      rw [← mul_assoc, mul_comm A (1+ε)]
      exact hh.trans (mul_lt_mul_of_pos_right h3 hw')
    have f1 : 0 ≤ v - ⌊v⌋ := Int.fract_nonneg _
    have f2 : v - ⌊v⌋ < 1 := Int.fract_lt_one _
    refine ⟨w, ⟨(u-⌊v⌋,v-⌊v⌋), ⟨⟨⟨?_,?_⟩,ht _ hu _⟩,
      ⟨⟨f1,by linarith⟩,ht _ hv _⟩⟩,?_⟩,?_⟩
    · dsimp; linarith
    · dsimp; linarith
    · change u-⌊v⌋-(v-⌊v⌋)=w; linarith
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw)]
      nlinarith
  rw [hF.closure_eq] at h
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,eq⟩ := h
  change u-v=t at eq
  refine ⟨v,hv.2,?_⟩
  rw [show v+t=u by linarith]
  exact hu.2

theorem grid {a b q : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (hq : 0 < q) (haq : a ≡ 1 [MOD q]) (hbq : b ≡ 1 [MOD q])
    {K : Set ℝ} (hK : IsClosed K)
    (ht : ∀ x ∈ K, ∀ z : ℤ, x-z ∈ K)
    (hA : ∀ x ∈ K, (a : ℝ)*x ∈ K) (hB : ∀ x ∈ K, (b : ℝ)*x ∈ K)
    (hn : K.Nonempty) (hi : ∀ x ∈ K, Irrational x)
    (k : ℕ) : ∃ x : ℝ, ∀ i : ℕ, i ≤ k → x+i*(1/(q:ℝ)) ∈ K := by
  let t := 1/(q:ℝ)
  have hp : 0 < t := by unfold t; positivity
  have hl : t ≤ 1 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast hq : (1:ℝ)≤q) |>.trans
    norm_num
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x, fun i h => by simpa [show i=0 by omega]⟩
  | succ k ih =>
    let L : Set ℝ := {x | ∀ i : ℕ, i ≤ k → x+i*t ∈ K}
    have sub : L ⊆ K := by
      intro x hx
      simpa using hx 0 (Nat.zero_le _)
    have closed : IsClosed L := by
      have he : L = ⋂ i : ℕ, ⋂ _ : i ≤ k, {x : ℝ | x+i*t ∈ K} := by
        ext x
        simp [L]
      rw [he]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        hK.preimage (continuous_id.add continuous_const)
    have trans : ∀ x ∈ L, ∀ z : ℤ, x-z ∈ L := by
      intro x hx z i h
      rw [sub_add_eq_add_sub]
      exact ht _ (hx i h) z
    have mul {m : ℕ} (hm : m ≡ 1 [MOD q]) (hh : ∀ x ∈ K, (m:ℝ)*x ∈ K) :
        ∀ x ∈ L, (m:ℝ)*x ∈ L := by
      obtain ⟨z,hz⟩ := hm.symm.dvd
      have e : (m:ℝ) - 1 = q*z := by exact_mod_cast hz
      have et : (m:ℝ)*t = t+z := by
        unfold t
        field_simp
        linarith
      intro x hx i h
      have h' := ht _ (hh _ (hx i h)) (i*z)
      push_cast at h'
      rw [show (m:ℝ)*x+i*t = (m:ℝ)*(x+i*t) - (i:ℝ)*z by
        linear_combination -(i:ℝ) * et]
      exact h'
    obtain ⟨x,hx⟩ := ih
    obtain ⟨v,hv,hw⟩ := difference ha hb hc closed trans (mul haq hA) (mul hbq hB)
      (show x ∈ L from hx) (hi _ (sub hx)) hp hl
    refine ⟨v, fun i h => ?_⟩
    cases i with
    | zero => exact hv 0 (Nat.zero_le _)
    | succ i =>
      change v + ((i+1 : ℕ) : ℝ)*t ∈ K
      rw [Nat.cast_add, Nat.cast_one, show v+((i:ℝ)+1)*t=v+t+i*t by ring]
      exact hw i (by omega)

/-- Rational point form of the topological two-multiplier theorem.
The argument uses arbitrarily close scales in the semigroup and
intersection with rational translates to build grids. -/
theorem rational {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    {K : Set ℝ} (hK : IsClosed K)
    (ht : ∀ x ∈ K, ∀ z : ℤ, x-z ∈ K)
    (hA : ∀ x ∈ K, (a : ℝ)*x ∈ K) (hB : ∀ x ∈ K, (b : ℝ)*x ∈ K)
    (hn : K.Nonempty) : ∃ q : ℚ, (q:ℝ) ∈ K := by
  by_contra hno
  have hi : ∀ x ∈ K, Irrational x := by
    rintro x hx ⟨q,rfl⟩
    exact hno ⟨q,hx⟩
  have hz : (0:ℝ) ∈ closure K := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt he
    let q := a*b*N+1
    have hq : 0 < q := by unfold q; omega
    have hq' : 0 < (q:ℝ) := by positivity
    have hnq : 1/(q:ℝ)<ε := by
      apply lt_of_le_of_lt _ hN
      apply one_div_le_one_div_of_le (by positivity)
      have : N+1 ≤ q := Nat.succ_le_succ (Nat.le_mul_of_pos_left N (by positivity))
      exact_mod_cast this
    have cop : (a*b).Coprime q :=
      Nat.Coprime.of_dvd_left (dvd_mul_right (a*b) N) (Nat.coprime_self_add_right.mpr (by simp))
    obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_left.mp cop
    have hφ := Nat.totient_pos.mpr hq
    have lift {u : ℕ} (hu : ∀ x ∈ K, (u:ℝ)*x ∈ K) :
        ∀ x ∈ K, ((u^q.totient:ℕ):ℝ)*x ∈ K := by
      intro x hx
      rw [Nat.cast_pow]
      exact iterate_mul hu _ hx
    obtain ⟨x,hx⟩ := grid (Nat.one_lt_pow hφ.ne' ha) (Nat.one_lt_pow hφ.ne' hb)
      ((hc.pow_left _).pow_right _) hq (Nat.ModEq.pow_totient ca) (Nat.ModEq.pow_totient cb)
      hK ht (lift hA) (lift hB) hn hi q
    let y := Int.fract x
    have hy : 0 ≤ y := Int.fract_nonneg _
    have hy' : y < 1 := Int.fract_lt_one _
    let i := ⌊(1-y)*(q:ℝ)⌋₊
    have hip : 0 ≤ (1-y)*(q:ℝ) := mul_nonneg (sub_nonneg.mpr hy'.le) hq'.le
    have hil : (i:ℝ) ≤ (1-y)*q := Nat.floor_le hip
    have hiu : (1-y)*q < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have hiq : i ≤ q := Nat.floor_le_of_le (by nlinarith)
    have hg := ht _ (hx i hiq) (⌊x⌋+1)
    push_cast at hg
    refine ⟨_,hg,?_⟩
    rw [Real.dist_eq]
    have hxy : y = x-⌊x⌋ := rfl
    apply lt_of_lt_of_le _ hnq.le
    rw [abs_lt]
    constructor <;> field_simp <;> nlinarith
  rw [hK.closure_eq] at hz
  exact hno ⟨0,by simpa⟩

end DilationOrbit

theorem OMA.solution : OMA.R_mo_209664_R1_H2_R1_H1_R1.H1 := by
  intro a b ha hb hc K hK ht hA hB hn
  exact DilationOrbit.rational ha hb hc hK ht hA hB hn
