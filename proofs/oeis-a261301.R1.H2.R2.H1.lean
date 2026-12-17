import OMAReductions.R_oeis_a261301_R1_H2_R2

/-! A quantitative necessary condition for a composite zero. -/
namespace GcdEventBudget
open OMA.S_oeis_a261301

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/reductions/oeis-a261301.R1.H2.R1.lean#L7-L10 (via LTS Wiki)
private theorem positive_step {i x : ℕ} (hi : 0 < i) (state : a i=x) (hx : 0 < x) :
    a (i+1)=x-Nat.gcd x i := by
  rw [a,if_neg hi.ne',state,← Int.ofNat_sub (Nat.le_of_dvd hx (Nat.gcd_dvd_left x i))]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/reductions/oeis-a261301.R1.H2.R1.lean#L12-L14 (via LTS Wiki)
private theorem reset {i : ℕ} (hi : 0 < i) (zero : a i=0) : a (i+1)=i := by
  rw [a,if_neg hi.ne',zero]
  simp

/-- In a run ending at a nonunit step or at a composite zero, the constant
sum i + a i has a small factor. A full period of it cannot fit in the run. -/
theorem first_stop {i n L : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hL : i + a i ≤ L) (hz : a n = 0) (hc : ¬n.Prime)
    (hpos : ∀ k, i ≤ k → k < n → 0 < a k) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ j < i + L.sqrt ∧ j + a j = i + a i ∧
      (j = n ∨ 1 < Nat.gcd (a j) j) ∧
      (∀ d, 1 < d → d ∣ i + a i → j < i + d) := by
  have hex : ∃ j, i ≤ j ∧ (j=n ∨ 1 < Nat.gcd (a j) j) := ⟨n,hin,Or.inl rfl⟩
  let j := Nat.find hex
  obtain ⟨hij,hj⟩ := Nat.find_spec hex
  change i ≤ j at hij
  change j=n ∨ 1 < Nat.gcd (a j) j at hj
  have hjn : j ≤ n := Nat.find_min' hex ⟨hin,Or.inl rfl⟩
  have hunit (k : ℕ) (hk : i ≤ k) (hkj : k < j) : Nat.gcd (a k) k = 1 := by
    have hu : ¬ 1 < Nat.gcd (a k) k := fun h => Nat.find_min hex hkj ⟨hk,Or.inr h⟩
    have := Nat.gcd_pos_of_pos_right (a k) (by omega : 0 < k)
    omega
  have hs (k : ℕ) (hk : i ≤ k) (hkj : k ≤ j) : k + a k = i + a i := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have ha := hpos k hk (by omega)
      have := ih (by omega)
      rw [positive_step (by omega) rfl ha, hunit k hk (by omega)]
      omega
  have he := hs j hij le_rfl
  have short (d : ℕ) (hd : 1 < d) (hdS' : d ∣ i + a i) : j < i + d := by
    by_contra! h
    let k := d*((j-1)/d)
    have heq : (j-1)%d+k = j-1 := Nat.mod_add_div _ _
    have := Nat.mod_lt (j-1) (by omega : 0 < d)
    have hik : i ≤ k := by omega
    have hkj : k < j := by omega
    have hdk : d ∣ k := dvd_mul_right _ _
    have hdS : d ∣ k + a k := by rw [hs k hik hkj.le];exact hdS'
    have hdg := Nat.dvd_gcd ((Nat.dvd_add_iff_right hdk).mpr hdS) hdk
    rw [hunit k hik hkj] at hdg
    have := Nat.le_of_dvd (by decide : 0 < 1) hdg
    omega
  refine ⟨j,hij,hjn,?_,he,hj,short⟩
  let S := i + a i
  have hS : ¬ S.Prime := by
    intro hp
    by_cases e : j = n
    · have hsn : S = n := by dsimp [S]; rw [e,hz] at he;omega
      exact hc (hsn ▸ hp)
    · have hg := hj.resolve_left e
      have ha : 0 < a j := hpos j hij (by omega)
      have hd : Nat.gcd (a j) j ∣ S := by
        change _ ∣ i + a i
        rw [← he]
        exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hh := Nat.le_of_dvd (by omega : 0 < j) (Nat.gcd_dvd_right (a j) j)
      have := hp.eq_one_or_self_of_dvd _ hd
      dsimp [S] at this
      omega
  let d := S.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (by dsimp [S]; omega : S ≠ 1)).two_le
  have hdL : d ≤ L.sqrt := by
    rw [Nat.le_sqrt,← pow_two]
    exact (Nat.minFac_sq_le_self (by dsimp [S];omega) hS).trans hL
  exact lt_of_lt_of_le (short d hd (Nat.minFac_dvd _)) (Nat.add_le_add_left hdL _)

def hits (i n : ℕ) := (Finset.Ico i n).filter fun k => 1 < Nat.gcd (a k) k

theorem budget {n L : ℕ} (hz : a n = 0) (hc : ¬n.Prime) (b : ℕ) :
    ∀ i, 2 ≤ i → i ≤ n → a i < i → i + a i ≤ L →
      (∀ k, i ≤ k → k < n → 0 < a k) → (hits i n).card ≤ b →
      n+1 ≤ i+(b+1)*L.sqrt ∧ n ≤ (i-a i+4*L.sqrt)*2^b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro i hi hin hai hl hpos hb
    obtain ⟨j,hij,hjn,hj,he,hg,_⟩ := first_stop hi hin hl hz hc hpos
    by_cases hn : j=n
    · rw [hn,hz] at he
      have hh := Nat.mul_le_mul_right L.sqrt (by omega : 1 ≤ b+1)
      have hd : n ≤ i-a i+4*L.sqrt := by omega
      exact ⟨by omega,hd.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩
    have hu := hg.resolve_left hn
    have hlt : hits (j+1) n ⊂ hits i n := by
      constructor
      · intro k hk
        obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hk
        obtain ⟨hkj,hkn⟩ := Finset.mem_Ico.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hh⟩
      · intro h
        have hmem : j ∈ hits i n := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),hu⟩
        have hh := (Finset.mem_Ico.mp (Finset.mem_filter.mp (h hmem)).1).1
        omega
    have hcnt := Finset.card_lt_card hlt
    have ha := hpos j hij (by omega)
    have hstep := positive_step (i:=j) (by omega) rfl ha
    have hdiv := Nat.dvd_sub (Nat.gcd_dvd_right (a j) j) (Nat.gcd_dvd_left (a j) j)
    have hd := Nat.le_of_dvd (by omega : 0 < j - a j) hdiv
    obtain ⟨hw,hw'⟩ := ih (b-1) (by omega) (j+1) (by omega) (by omega)
      (by omega) (by omega) (fun k hk => hpos k (by omega)) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hw
    constructor
    · rw [Nat.add_mul,one_mul];omega
    · apply hw'.trans
      have hh : j+1-a (j+1)+4*L.sqrt ≤ (i-a i+4*L.sqrt)*2 := by omega
      calc
        _ ≤ ((i-a i+4*L.sqrt)*2)*2^(b-1) := Nat.mul_le_mul_right _ hh
        _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]

theorem obstruction : ∀ p n : ℕ, 0 < p → p < n → a p = 0 → a n = 0 →
    (∀ i : ℕ, p < i → i < n → 0 < a i) → ¬ n.Prime →
    let R := Nat.sqrt (2*p+1)
    let h := ((Finset.Ico (p+1) n).filter fun i => 1 < Nat.gcd (a i) i).card
    n-p ≤ (h+1)*R ∧ n ≤ (1+4*R)*2^h := by
  intro p n hp hpn h0 hz hpos hc
  have hr := reset hp h0
  have h := budget (L:=2*p+1) hz hc (hits (p+1) n).card (p+1) (by omega) hpn
    (by omega) (by omega) (fun k hk => hpos k hk) le_rfl
  change n-p ≤ ((hits (p+1) n).card+1)*_ ∧ n ≤ _*2^(hits (p+1) n).card
  rw [hr,show p+1-p = 1 by omega] at h
  exact ⟨by omega,h.2⟩

end GcdEventBudget

namespace GcdEventBudget
open OMA.S_oeis_a261301

def w (r : ℕ) : ℕ :=
  [4,3,2,6,0,4,3,2,1,5,4,3,7,1,0].getD r 0

theorem limit (r : ℕ) (h : r < 15) : w r ≤ 7 := by
  interval_cases r <;> decide

/-- A potential for the small divisors 3 and 5, checked over the fifteen states. -/
theorem table : ∀ r : Fin 15, ∀ g : Fin 13,
    1 < g.val → g.val % 2 = 1 →
    (3 ∣ g.val → 3 ∣ r.val) → (5 ∣ g.val → 5 ∣ r.val) →
    5 * min g.val (if 3 ∣ r.val then 3 else if 5 ∣ r.val then 5 else g.val)
      + w ((r.val+16-g.val)%15) + 6 ≤ 6*g.val + w r.val := by
  decide +kernel

theorem price {S S' g len : ℕ} (ht : S' + g = S + 1)
    (hg : 1 < g) (ho : g % 2 = 1) (hd : g ∣ S)
    (hs : ∀ d, 1 < d → d ∣ S → len ≤ d) :
    5*len + w (S'%15) + 6 ≤ 6*g + w (S%15) := by
  have hl := hs g hg hd
  by_cases hu : g < 13
  · have hr := Nat.mod_lt S (by decide : 0 < 15)
    have h3 : 3 ∣ S%15 ↔ 3 ∣ S := by omega
    have h5 : 5 ∣ S%15 ↔ 5 ∣ S := by omega
    have he := table ⟨S%15,hr⟩ ⟨g,hu⟩ hg ho
      (fun h => h3.mpr (dvd_trans h hd)) (fun h => h5.mpr (dvd_trans h hd))
    dsimp only at he
    rw [show (S%15+16-g)%15 = S'%15 by omega] at he
    have hle : len ≤ min g (if 3 ∣ S%15 then 3 else if 5 ∣ S%15 then 5 else g) := by
      apply le_min hl
      split
      · exact hs 3 (by decide) (h3.mp ‹_›)
      split
      · exact hs 5 (by decide) (h5.mp ‹_›)
      exact hl
    omega
  · have := limit (S'%15) (by omega)
    omega

theorem potential {n : ℕ} (hz : a n = 0) (hc : ¬n.Prime) (b : ℕ) :
    ∀ i, 2 ≤ i → i ≤ n → n-i ≤ b → (i+a i)%2 = 1 →
      (∀ k, i ≤ k → k < n → 0 < a k) →
      11*n+5 ≤ 5*i+6*(i+a i)+w ((i+a i)%15)+5*n.sqrt := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro i hi hin hb ho hpos
    obtain ⟨j,hij,hjn,hj,he,hg,hs⟩ :=
      first_stop hi hin (le_refl (i+a i)) hz hc hpos
    by_cases hn : j=n
    · rw [hn,hz] at he
      rw [show i+a i=n by omega] at hj
      omega
    have hu := hg.resolve_left hn
    have ha := hpos j hij (by omega)
    have hstep := positive_step (i:=j) (by omega) rfl ha
    let g := Nat.gcd (a j) j
    have hd : g ∣ i+a i := by
      rw [← he]
      exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hog : g%2 = 1 := by
      by_contra! h
      have hh := dvd_trans (show 2 ∣ g by omega) hd
      omega
    have hle : g ≤ a j := Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
    have ht : j+1+a (j+1)+g = i+a i+1 := by
      change a (j+1) = a j - g at hstep
      omega
    have hw := price (len:=j+1-i) ht hu hog hd (fun d ht h => by have := hs d ht h; omega)
    have hh := ih (n-(j+1)) (by omega) (j+1) (by omega) (by omega) le_rfl
      (by omega) (fun k hk => hpos k (by omega))
    omega

theorem drift {p n : ℕ} (hp : 0 < p) (hpn : p < n) (h0 : a p = 0)
    (hz : a n = 0) (hpos : ∀ i : ℕ, p < i → i < n → 0 < a i)
    (hc : ¬n.Prime) : 11*n ≤ 17*p+13+5*n.sqrt := by
  have hr := reset hp h0
  have h := potential hz hc n (p+1) (by omega) hpn (by omega) (by omega)
    (fun k hk => hpos k hk)
  have := limit ((p+1+a (p+1))%15) (by omega)
  omega

theorem growth {p n : ℕ} (h : 11*n ≤ 17*p+13+5*n.sqrt) (hn : 3000 < n) :
    25*n < 39*p := by
  have hsq := Nat.sqrt_le' n
  have he : 50*n.sqrt+130 ≤ n := by
    by_cases h0 : n.sqrt ≤ 57
    · omega
    · nlinarith
  omega

theorem joint : ∀ p n : ℕ, 0 < p → p < n → a p = 0 → a n = 0 →
    (∀ i : ℕ, p < i → i < n → 0 < a i) → ¬ n.Prime →
    let R := Nat.sqrt (2*p+1)
    let h := ((Finset.Ico (p+1) n).filter fun i => 1 < Nat.gcd (a i) i).card
    n-p ≤ (h+1)*R ∧ n ≤ (1+4*R)*2^h ∧
      11*n ≤ 17*p+13+5*n.sqrt ∧ (3000 < n → 25*n < 39*p) := by
  intro p n hp hpn h0 hz hpos hc
  obtain ⟨hu,hv⟩ := obstruction p n hp hpn h0 hz hpos hc
  have hd := drift hp hpn h0 hz hpos hc
  exact ⟨hu,hv,hd,growth hd⟩

end GcdEventBudget

theorem OMA.solution : OMA.R_oeis_a261301_R1_H2_R2.H1 := GcdEventBudget.joint
