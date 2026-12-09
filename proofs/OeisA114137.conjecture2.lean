import FormalConjectures.OEIS.«114137»

/-! Two disjoint covering systems yield an odd offset that never gives a semiprime. -/

namespace A114137Cover

open scoped ArithmeticFunction.Omega

private def gap : ℕ := 540116963086372950416020252444056834834397468153870722613808923758552325258329600015195536434316150865047256177271991511611230912655965897541633233537969

private theorem row_divides {n p d r : ℕ}
    (hn : n % d = r) (hp : 2 ^ d ≡ 1 [MOD p])
    (hr : 2 ^ r + gap ≡ 0 [MOD p]) : p ∣ 2 ^ n + gap := by
  have hsplit : d * (n / d) + r = n := by
    simpa only [hn] using Nat.div_add_mod n d
  have hpower : 2 ^ n ≡ 2 ^ r [MOD p] := calc
    2 ^ n = (2 ^ d) ^ (n / d) * 2 ^ r := by rw [← pow_mul, ← pow_add, hsplit]
    _ ≡ 1 ^ (n / d) * 2 ^ r [MOD p] := (hp.pow _).mul_right _
    _ = 2 ^ r := by simp
  exact Nat.modEq_zero_iff_dvd.mp ((hpower.add_right gap).trans hr)

private def primesA : List ℕ :=
  [5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 109, 151, 241, 331]

private theorem coverA (n : ℕ) :
    ∃ p ∈ primesA, p ∣ 2 ^ n + gap := by
  obtain ⟨p, hp, h⟩ := (by decide +kernel : ∀ r < 360, ∃ p ∈ primesA, 2 ^ 360 ≡ 1 [MOD p] ∧
    2 ^ r + gap ≡ 0 [MOD p]) _ (n.mod_lt (by omega))
  exact ⟨p, hp, row_divides rfl h.1 h.2⟩

private structure CoverRow where
  prime : ℕ
  period : ℕ
  residue : ℕ
  deriving DecidableEq

private def rowsB : List CoverRow := [
  ⟨7416361, 140, 0⟩, ⟨71, 35, 28⟩, ⟨281, 70, 56⟩, ⟨86171, 70, 14⟩, ⟨122921, 35, 7⟩,
  ⟨29, 28, 4⟩, ⟨43, 14, 8⟩, ⟨113, 28, 12⟩, ⟨127, 7, 2⟩, ⟨337, 21, 20⟩,
  ⟨1429, 84, 48⟩, ⟨5419, 42, 34⟩, ⟨15790321, 56, 24⟩, ⟨5153, 112, 52⟩, ⟨449, 224, 108⟩,
  ⟨2689, 224, 220⟩, ⟨257, 16, 2⟩, ⟨65537, 32, 10⟩, ⟨641, 64, 26⟩, ⟨6700417, 64, 58⟩,
  ⟨97, 48, 6⟩, ⟨673, 48, 30⟩, ⟨433, 72, 14⟩, ⟨38737, 72, 38⟩, ⟨577, 144, 62⟩,
  ⟨1153, 288, 134⟩, ⟨6337, 288, 278⟩, ⟨23, 11, 0⟩, ⟨67, 66, 46⟩, ⟨89, 11, 4⟩,
  ⟨353, 88, 6⟩, ⟨397, 44, 30⟩, ⟨683, 22, 10⟩, ⟨2113, 44, 34⟩, ⟨7393, 264, 190⟩,
  ⟨20857, 66, 16⟩, ⟨312709, 132, 106⟩, ⟨599479, 33, 31⟩, ⟨3, 2, 1⟩]

private def primesB : List ℕ := rowsB.map CoverRow.prime

private def hit (m r : ℕ) : Bool :=
  rowsB.any fun row => m % row.period == 0 && r % row.period == row.residue

/-- A passed node either matches a covering row, or all its refinements pass.
Refinements split n ≡ r mod m by its next digit in radix k. -/
private def covers (m r : ℕ) : List ℕ → Bool
  | [] => hit m r
  | k :: ks => hit m r ||
      (k != 0 && (List.range k).all fun j => covers (m*k) (r+m*j) ks)

private theorem hit_sound {m r n : ℕ} (h : hit m r = true) (hn : n % m = r) :
    ∃ row ∈ rowsB, n % row.period = row.residue := by
  obtain ⟨row,hm,hp⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at hp
  exact ⟨row,hm,by rw [← Nat.mod_mod_of_dvd n hp.1, hn, hp.2]⟩

private theorem covers_sound (ks : List ℕ) (m r n : ℕ)
    (hm : 0 < m) (hn : n % m = r) (passed : covers m r ks = true) :
    ∃ row ∈ rowsB, n % row.period = row.residue := by
  induction ks generalizing m r with
  | nil => exact hit_sound passed hn
  | cons k ks ih =>
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at passed
    rcases passed with hitHere | ⟨hk,all⟩
    · exact hit_sound hitHere hn
    · let u := n % (m*k)
      let j := u/m
      have hm' : 0 < m*k := Nat.mul_pos hm hk.bot_lt
      have hj : j < k := (Nat.div_lt_iff_lt_mul hm).mpr
        (by simpa only [u, Nat.mul_comm] using Nat.mod_lt n hm')
      have hmod : u % m = r := (Nat.mod_mod_of_dvd n (dvd_mul_right m k)).trans hn
      have hu : u = r+m*j := by
        simpa [j, hmod, Nat.add_comm] using (Nat.div_add_mod u m).symm
      exact ih (m*k) (r+m*j) hm' hu (List.all_eq_true.mp all j (List.mem_range.mpr hj))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem coverB (n : ℕ) : ∃ p ∈ primesB, p ∣ 2 ^ n + gap := by
  obtain ⟨row,hr,hn⟩ := covers_sound [2,2,7,2,2,3,11,2,5,2,3] 1 0 n
    (by decide) (Nat.mod_one n) (by decide +kernel)
  obtain ⟨hp,hg⟩ := (by decide +kernel : ∀ row ∈ rowsB,
    2 ^ row.period ≡ 1 [MOD row.prime] ∧ 2 ^ row.residue + gap ≡ 0 [MOD row.prime]) row hr
  exact ⟨row.prime,List.mem_map_of_mem hr,row_divides hn hp hg⟩

private theorem factor_bounds : ∀ p ∈ primesA, ∀ q ∈ primesB,
    1 < p ∧ 1 < q ∧ Nat.Coprime p q ∧ p * q < gap := by decide

private theorem cardFactors_pos {m : ℕ} (hm : 1 < m) : 1 ≤ Ω m := by
  by_contra! h
  have hh : Ω m = 0 := by omega
  obtain hh | hh := ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hh <;> omega

private theorem no_semiprime (n : ℕ) : ¬ (2 ^ n + gap).IsSemiprime := by
  intro h
  obtain ⟨p, hpa, hp⟩ := coverA n
  obtain ⟨q, hqb, hq⟩ := coverB n
  obtain ⟨hp', hq', hc, hlt⟩ := factor_bounds p hpa q hqb
  obtain ⟨d, hd⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have hd' : 1 < d := by
    by_contra! hd'
    interval_cases d
    · exact h.1 (by simpa only [Nat.mul_zero] using hd)
    · have hg : gap ≤ 2 ^ n + gap := Nat.le_add_left _ _
      rw [Nat.mul_one] at hd
      omega
  have hd0 : d ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hf := h.2
  change Ω (2 ^ n + gap) = 2 at hf
  rw [hd, ArithmeticFunction.cardFactors_mul (mul_ne_zero hp0 hq0) hd0,
    ArithmeticFunction.cardFactors_mul hp0 hq0] at hf
  have hpF := cardFactors_pos hp'
  have hqF := cardFactors_pos hq'
  have hdF := cardFactors_pos hd'
  omega

theorem disproof : ¬ (∀ k : ℕ, Odd k → ∃ n : ℕ, OeisA114137.a n = k) := by
  intro h
  obtain ⟨n, hn⟩ := h gap (by decide)
  let s : Set ℕ := {v | 2 ^ n < v ∧ v.IsSemiprime ∧ Odd v}
  change sInf s - 2 ^ n = gap at hn
  have hgap : 0 < gap := by decide
  have hnonempty : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty, Nat.zero_sub] at hn
    omega
  have hv := Nat.sInf_mem hnonempty
  have heq : sInf s = 2 ^ n + gap := by omega
  exact no_semiprime n (heq ▸ hv.2.1)

end A114137Cover

theorem OMA.disproof : ¬ (type_of% @OeisA114137.conjecture2) := A114137Cover.disproof

