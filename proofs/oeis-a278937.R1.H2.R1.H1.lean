import OMAReductions.R_oeis_a278937_R1_H2_R1

namespace SparseDecimalCube

def Good (x : ℕ) : Prop := ∀ i : ℕ, x / 10^i % 10 ≤ 3

theorem of_digits {x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, d ≤ 3) : Good x := by
  intro i
  rw [← Nat.getD_digits x i (by decide : 2 ≤ 10),List.getD_eq_getElem?_getD]
  by_cases e : i < (Nat.digits 10 x).length
  · rw [List.getElem?_eq_getElem e]
    exact h _ (List.getElem_mem e)
  · simp [List.getElem?_eq_none (by omega : (Nat.digits 10 x).length ≤ i)]

theorem splitAtGap (x u : ℕ) :
    Good x ↔ Good (x % 10^u) ∧ Good (x / 10^u) := by
  have low (i : ℕ) (h : i < u) : x % 10^u / 10^i % 10 = x / 10^i % 10 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ h)]
  constructor
  · intro hx
    constructor
    · intro i
      by_cases hi : i < u
      · rw [low i hi]; exact hx i
      · have ht : x % 10^u < 10^i :=
          lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt ht]; decide
    · intro i
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hx _
  · rintro ⟨hl,hh⟩ i
    by_cases hi : i < u
    · rw [← low i hi]; exact hl i
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    simpa [Nat.div_div_eq_div_mul,pow_add] using hh j

/-- Two gaps are interchangeable if they agree or both flush all possible carries. -/
def Gap (i j : ℕ) : Prop := i = j ∨ (5 ≤ i ∧ 5 ≤ j)

theorem gapAdd {i j k l : ℕ} (h : Gap i j) (g : Gap k l) : Gap (i+k) (j+l) := by
  unfold Gap at *
  omega

def Sim (b x y : ℕ) : Prop := ∀ t ≤ b, Good (t+x) → Good (t+y)

theorem step {b x y c i j : ℕ} (g : Gap i j) (bound : b+c < 100000)
    (tail : Sim (b+c) x y) : Sim b (c + 10^i*x) (c + 10^j*y) := by
  intro t ht
  rw [← add_assoc,← add_assoc,splitAtGap _ i, splitAtGap (t+c+10^j*y) j,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity)]
  rcases g with rfl | ⟨hi,hj⟩
  · exact fun h => ⟨h.1,tail _ (le_trans (Nat.div_le_self _ _) (by omega)) h.2⟩
  · have aux (k : ℕ) (hk : 5 ≤ k) : t+c < 10^k :=
      lt_of_lt_of_le (by omega : t+c < 10^5) (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.mod_eq_of_lt (aux _ hi),Nat.mod_eq_of_lt (aux _ hj),
      Nat.div_eq_of_lt (aux _ hi),Nat.div_eq_of_lt (aux _ hj)]
    exact fun h => ⟨h.1, tail 0 (Nat.zero_le _) h.2⟩

theorem tenTerms {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ}
    {i1 j1 i2 j2 i3 j3 i4 j4 i5 j5 i6 j6 i7 j7 i8 j8 i9 j9 : ℕ}
    (h : c0+c1+c2+c3+c4+c5+c6+c7+c8+c9 < 100000)
    (h1 : Gap i1 j1) (h2 : Gap i2 j2) (h3 : Gap i3 j3) (h4 : Gap i4 j4) (h5 : Gap i5 j5) (h6 : Gap i6 j6) (h7 : Gap i7 j7) (h8 : Gap i8 j8) (h9 : Gap i9 j9) :
    Good (c0 + 10^(i1) * (c1 + 10^(i2) * (c2 + 10^(i3) * (c3 + 10^(i4) * (c4 + 10^(i5) * (c5 + 10^(i6) * (c6 + 10^(i7) * (c7 + 10^(i8) * (c8 + 10^(i9) * (c9)))))))))) →
    Good (c0 + 10^(j1) * (c1 + 10^(j2) * (c2 + 10^(j3) * (c3 + 10^(j4) * (c4 + 10^(j5) * (c5 + 10^(j6) * (c6 + 10^(j7) * (c7 + 10^(j8) * (c8 + 10^(j9) * (c9)))))))))) := by
  suffices hh : Sim 0
      (c0 + 10^(i1) * (c1 + 10^(i2) * (c2 + 10^(i3) * (c3 + 10^(i4) * (c4 + 10^(i5) * (c5 + 10^(i6) * (c6 + 10^(i7) * (c7 + 10^(i8) * (c8 + 10^(i9) * (c9))))))))))
      (c0 + 10^(j1) * (c1 + 10^(j2) * (c2 + 10^(j3) * (c3 + 10^(j4) * (c4 + 10^(j5) * (c5 + 10^(j6) * (c6 + 10^(j7) * (c7 + 10^(j8) * (c8 + 10^(j9) * (c9)))))))))) by
    simpa only [zero_add] using hh 0 le_rfl
  apply step h1 (by omega)
  apply step h2 (by omega)
  apply step h3 (by omega)
  apply step h4 (by omega)
  apply step h5 (by omega)
  apply step h6 (by omega)
  apply step h7 (by omega)
  apply step h8 (by omega)
  apply step h9 (by omega)
  exact fun _ _ ht => ht

theorem expand0 (a b c x y : ℕ) :
    (a + 10^(x) * (b + 10^(x+x+y) * c))^3 =
    a^3 + 10^(x) * (3*a^2*b + 10^(x) * (3*a*b^2 + 10^(x) * (b^3 + 10^(y) * (3*a^2*c + 10^(x) * (6*a*b*c + 10^(x) * (3*b^2*c + 10^(x+y) * (3*a*c^2 + 10^(x) * (3*b*c^2 + 10^(x+x+y) * (c^3))))))))) := by
  simp only [pow_add]
  ring

theorem sector0 {a b c x y x' y' : ℕ} (h : (a+b+c)^3 < 100000)
    (hx : Gap x x') (hy : Gap y y') :
    Good ((a + 10^(x) * (b + 10^(x+x+y) * c))^3) →
    Good ((a + 10^(x') * (b + 10^(x'+x'+y') * c))^3) := by
  rw [expand0,expand0]
  apply tenTerms _ hx hx hx hy hx hx (gapAdd hx hy) hx (gapAdd (gapAdd hx hx) hy)
  convert h using 1
  ring

theorem expand1 (a b c x y : ℕ) :
    (a + 10^(x+y) * (b + 10^(x+x+y) * c))^3 =
    a^3 + 10^(x+y) * (3*a^2*b + 10^(x+y) * (3*a*b^2 + 10^(x) * (3*a^2*c + 10^(y) * (b^3 + 10^(x) * (6*a*b*c + 10^(x+y) * (3*b^2*c + 10^(x) * (3*a*c^2 + 10^(x+y) * (3*b*c^2 + 10^(x+x+y) * (c^3))))))))) := by
  simp only [pow_add]
  ring

theorem sector1 {a b c x y x' y' : ℕ} (h : (a+b+c)^3 < 100000)
    (hx : Gap x x') (hy : Gap y y') :
    Good ((a + 10^(x+y) * (b + 10^(x+x+y) * c))^3) →
    Good ((a + 10^(x'+y') * (b + 10^(x'+x'+y') * c))^3) := by
  rw [expand1,expand1]
  apply tenTerms _ (gapAdd hx hy) (gapAdd hx hy) hx hy hx (gapAdd hx hy) hx (gapAdd hx hy) (gapAdd (gapAdd hx hx) hy)
  convert h using 1
  ring

theorem expand2 (a b c x y : ℕ) :
    (a + 10^(x+x+y) * (b + 10^(x+y) * c))^3 =
    a^3 + 10^(x+x+y) * (3*a^2*b + 10^(x+y) * (3*a^2*c + 10^(x) * (3*a*b^2 + 10^(x+y) * (6*a*b*c + 10^(x) * (b^3 + 10^(y) * (3*a*c^2 + 10^(x) * (3*b^2*c + 10^(x+y) * (3*b*c^2 + 10^(x+y) * (c^3))))))))) := by
  simp only [pow_add]
  ring

theorem sector2 {a b c x y x' y' : ℕ} (h : (a+b+c)^3 < 100000)
    (hx : Gap x x') (hy : Gap y y') :
    Good ((a + 10^(x+x+y) * (b + 10^(x+y) * c))^3) →
    Good ((a + 10^(x'+x'+y') * (b + 10^(x'+y') * c))^3) := by
  rw [expand2,expand2]
  apply tenTerms _ (gapAdd (gapAdd hx hx) hy) (gapAdd hx hy) hx (gapAdd hx hy) hx hy hx (gapAdd hx hy) (gapAdd hx hy)
  convert h using 1
  ring

theorem expand3 (a b c x y : ℕ) :
    (a + 10^(x+x+y) * (b + 10^(x) * c))^3 =
    a^3 + 10^(x+x+y) * (3*a^2*b + 10^(x) * (3*a^2*c + 10^(x+y) * (3*a*b^2 + 10^(x) * (6*a*b*c + 10^(x) * (3*a*c^2 + 10^(y) * (b^3 + 10^(x) * (3*b^2*c + 10^(x) * (3*b*c^2 + 10^(x) * (c^3))))))))) := by
  simp only [pow_add]
  ring

theorem sector3 {a b c x y x' y' : ℕ} (h : (a+b+c)^3 < 100000)
    (hx : Gap x x') (hy : Gap y y') :
    Good ((a + 10^(x+x+y) * (b + 10^(x) * c))^3) →
    Good ((a + 10^(x'+x'+y') * (b + 10^(x') * c))^3) := by
  rw [expand3,expand3]
  apply tenTerms _ (gapAdd (gapAdd hx hx) hy) hx (gapAdd hx hy) hx hx hy hx hx hx
  convert h using 1
  ring

theorem compress {a b c u v : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (hu : 0 < u) (hv : 0 < v) (hg : Good ((a + 10^u * (b + 10^v * c)) ^ 3)) :
    ∃ r s : ℕ, 0 < r ∧ r ≤ 15 ∧ 0 < s ∧ s ≤ 15 ∧
      Good ((a + 10^r * (b + 10^s * c)) ^ 3) := by
  have ht : (a+b+c)^3 < 100000 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : a+b+c ≤ 27) 3) (by decide)
  have cut (x : ℕ) : Gap x (min x 5) := by unfold Gap; omega
  by_cases h : u+u ≤ v
  · have hh := sector0 ht (cut u) (cut (v-u-u)) (a := a) (b := b) (c := c)
    rw [show u+u+(v-u-u) = v by omega] at hh
    exact ⟨_,_,by omega,by omega,by omega,by omega,hh hg⟩
  by_cases i : u ≤ v
  · have hh := sector1 ht (cut (v-u)) (cut (u+u-v)) (a := a) (b := b) (c := c)
    rw [show v-u+(u+u-v) = u by omega, show v-u+(v-u)+(u+u-v) = v by omega] at hh
    exact ⟨_,_,by omega,by omega,by omega,by omega,hh hg⟩
  by_cases j : v+v ≤ u
  · have hh := sector3 ht (cut v) (cut (u-v-v)) (a := a) (b := b) (c := c)
    rw [show v+v+(u-v-v) = u by omega] at hh
    exact ⟨_,_,by omega,by omega,by omega,by omega,hh hg⟩
  · have hh := sector2 ht (cut (u-v)) (cut (v+v-u)) (a := a) (b := b) (c := c)
    rw [show u-v+(v+v-u) = v by omega, show u-v+(u-v)+(v+v-u) = u by omega] at hh
    exact ⟨_,_,by omega,by omega,by omega,by omega,hh hg⟩

def scan (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ f n => Nat.ble (n%10) 3 && f (n/10)) k

def below (k : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => f i && r) k

def check : Bool :=
  below 15 fun i => below 9 fun x =>
    let u := i+1
    let a := x+1
    !scan u (a^3) || below 10 fun b => below 15 fun j =>
      let v := j+1
      let z := a + 10^u * b
      !scan v (z^3 / 10^u) || below 10 fun c =>
        (Nat.beq a 1 && Nat.ble b 1 && Nat.ble c 1 && Nat.beq (b*c) 0) ||
          !scan 63 ((z + 10^(u+v)*c)^3 / 10^(u+v))

set_option maxHeartbeats 2000000 in
theorem certified : check = true := by decide +kernel

theorem part {x z u k : ℕ} (h : Good x) (he : x ≡ z [MOD 10^(u+k)]) :
    scan k (z / 10^u) = true := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    change (Nat.ble (z / 10^u % 10) 3 && scan k (z / 10^u / 10)) = true
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.div_div_eq_div_mul,← pow_succ]
    constructor
    · have he' : x % (10^u * 10) = z % (10^u * 10) :=
        he.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ (by omega))
      rw [← Nat.mod_mul_right_div_self,← he', Nat.mod_mul_right_div_self]
      exact h _
    · apply ih
      rwa [show u+1+k = u+(k+1) by omega]

theorem takeBelow {n : ℕ} {f : ℕ → Bool} (h : below n f = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && below n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | e
    · exact h.1
    exact ih h.2 e

theorem finite_case {a b c u v : ℕ} (ha : 0 < a) (ha' : a < 10)
    (hb : b < 10) (hc : c < 10) (hu : 0 < u) (hu' : u ≤ 15) (hv : 0 < v) (hv' : v ≤ 15)
    (h : Good ((a + 10^u * (b + 10^v * c)) ^ 3)) :
    a = 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ b*c = 0 := by
  have ha0 : scan u (a^3) = true := by
    have e : (a + 10^u * (b + 10^v * c)) ≡ a [MOD 10^(0+u)] := by
      simp only [Nat.ModEq,zero_add,Nat.add_mul_mod_self_left]
    simpa using part h (e.pow 3)
  have hb0 : scan v ((a + 10^u*b)^3 / 10^u) = true := by
    apply part h
    apply Nat.ModEq.pow
    rw [show a + 10^u * (b + 10^v * c) = (a + 10^u*b) + 10^(u+v)*c by rw [pow_add]; ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have hc0 : scan 63 ((a + 10^u*b + 10^(u+v)*c)^3 / 10^(u+v)) = true := by
    rw [show a + 10^u*b + 10^(u+v)*c = a + 10^u * (b + 10^v * c) by rw [pow_add]; ring]
    exact part h (Nat.ModEq.refl _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have row := takeBelow (takeBelow certified i (by omega)) x (by omega)
  simp only [ha0,Bool.not_true,Bool.false_or] at row
  have col := takeBelow (takeBelow row b hb) j (by omega)
  simp only [hb0,Bool.not_true,Bool.false_or] at col
  have ok := takeBelow col c hc
  simp only [hc0,Bool.not_true,Bool.or_false,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem sparse :
  ∀ a b c u v : ℕ, 0 < a → a < 10 → b < 10 → c < 10 → 0 < u → 0 < v →
    (∀ d ∈ Nat.digits 10 ((a + 10^u * (b + 10^v * c)) ^ 3), d ≤ 3) →
    a = 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ b*c = 0 := by
  intro a b c u v ha ha' hb hc hu hv hd
  obtain ⟨r,s,hr,hr',hs,hs',hg⟩ := compress ha' hb hc hu hv (of_digits hd)
  exact finite_case ha ha' hb hc hr hr' hs hs' hg

end SparseDecimalCube

theorem OMA.solution : OMA.R_oeis_a278937_R1_H2_R1.H1 := SparseDecimalCube.sparse
