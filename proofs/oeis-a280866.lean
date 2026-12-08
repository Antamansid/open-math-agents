import OMAStatements.S_oeis_a280866

open OMA.S_oeis_a280866

private noncomputable abbrev seen (i : ℕ) := (state i).2.2
private noncomputable abbrev req (i : ℕ) := needed (state i).1 (a i)

private theorem need_pos (u v : ℕ) : 0 < needed u v := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

private theorem need_dvd (u v : ℕ) : needed u v ∣ v := by
  exact (Finset.prod_dvd_prod_of_subset _ v.primeFactors id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd v)

private theorem next_spec (i : ℕ) : IsLeast (candidates (state i)) (a (i+1)) := by
  have hn : (candidates (state i)).Nonempty := by
    let M := (seen i).sup id
    refine ⟨req i*(M+1), Nat.mul_pos (need_pos _ _) (Nat.succ_pos _), ?_, dvd_mul_right _ _⟩
    intro h
    have hu : req i*(M+1) ≤ M := Finset.le_sup (f := id) h
    have hl : M+1 ≤ req i*(M+1) := Nat.le_mul_of_pos_left _ (need_pos _ _)
    omega
  exact ⟨Nat.sInf_mem hn, fun _ hx => Nat.sInf_le hx⟩

private theorem pos (i : ℕ) : 0 < a i := by
  cases i with
  | zero => decide
  | succ i => exact (next_spec i).1.1

private theorem seen_eq (i : ℕ) : seen i = (Finset.range (i+1)).image a := by
  induction i with
  | zero => simp [seen, state, a]
  | succ i ih =>
    change insert (a (i+1)) (seen i) = _
    rw [Finset.range_add_one, Finset.image_insert, ih]

private theorem mem_seen {x i : ℕ} : x ∈ seen i ↔ ∃ j ≤ i, a j = x := by
  simp [seen_eq]

private theorem mem_now (i : ℕ) : a i ∈ seen i := mem_seen.mpr ⟨i, le_rfl, rfl⟩

private theorem distinct : Function.Injective a := by
  have sep {i j : ℕ} (hl : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro he
    exact (next_spec k).1.2.1 (mem_seen.mpr ⟨i, by omega, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hl|heq|hg
  · exact (sep hl he).elim
  · exact heq
  · exact (sep hg he.symm).elim

private theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  exact Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 distinct.nat_tendsto_atTop) (B+1))

private theorem new_prime (N : ℕ) :
    ∃ i ≥ N, ∃ p : ℕ, p.Prime ∧ p ∣ a (i+1) ∧ ∀ y ∈ seen i, ¬ p ∣ y := by
  classical
  by_contra! noNew
  let M := (seen N).sup id
  have bounded (j : ℕ) : ∀ x ∈ seen (N+j), ∀ p : ℕ, p.Prime → p ∣ x → p ≤ M := by
    induction j with
    | zero =>
      intro x hx p _ hp
      obtain ⟨t, _, ht⟩ := mem_seen.mp hx
      exact (Nat.le_of_dvd (ht ▸ pos t) hp).trans (Finset.le_sup (f := id) hx)
    | succ j ih =>
      intro x hx p hprime hp
      rcases Finset.mem_insert.mp hx with he|ho
      · change x = a (N+j+1) at he
        obtain ⟨y,hy,hd⟩ := noNew (N+j) (by omega) p hprime (he ▸ hp)
        exact ih y hy p hprime hd
      · exact ih x ho p hprime hp
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (M+1)
  let s := Finset.Icc 1 M
  let B := ∏ d ∈ s, d
  have hB : 0 < B := Finset.prod_pos fun d hd => (Finset.mem_Icc.mp hd).1
  obtain ⟨K,hK⟩ := escapes (B*q)
  let i := N+K
  have bd := bounded K
  have sub : ((a i).primeFactors.filter (fun p => ¬ p ∣ (state i).1)) ⊆ s := by
    intro p hp
    have h := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨h.1.pos,bd _ (mem_now i) _ h.1 h.2.1⟩
  have hr : req i ≤ B := Nat.le_of_dvd hB (Finset.prod_dvd_prod_of_subset _ s id sub)
  have fresh : req i*q ∉ seen i := by
    intro hx
    have := bd _ hx q hqp (dvd_mul_left _ _)
    omega
  have low := (next_spec i).2 (show req i*q ∈ candidates (state i) from
    ⟨Nat.mul_pos (need_pos _ _) hqp.pos,fresh,dvd_mul_right _ _⟩)
  have high := hK (i+1) (by dsimp [i]; omega)
  exact (Nat.not_le_of_gt high) (low.trans (Nat.mul_le_mul_right q hr))

private theorem req_after {i p : ℕ} (hp : p.Prime) (hnew : ¬ p ∣ a i)
    (he : a (i+1) = req i*p) : req (i+1) = p := by
  change needed (a i) (a (i+1)) = p
  have hs : (a (i+1)).primeFactors.filter (fun d => ¬ d ∣ a i) = {p} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (pos (i+1)).ne', Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd,hdv⟩,hno⟩
      rw [he] at hdv
      rcases hd.dvd_mul.mp hdv with h|h
      · exact (hno (h.trans (need_dvd _ _))).elim
      · exact ((Nat.dvd_prime hp).mp h).resolve_left hd.ne_one
    · rintro rfl
      exact ⟨⟨hp, he ▸ dvd_mul_left _ _⟩,hnew⟩
  simp [needed,hs]

private theorem free_after {i : ℕ} (h : a (i+1) ∣ a i) : req (i+1) = 1 := by
  change needed (a i) (a (i+1)) = 1
  unfold needed
  rw [Finset.filter_false_of_mem fun _ hp => not_not.mpr ((Nat.dvd_of_mem_primeFactors hp).trans h),
    Finset.prod_empty]

theorem OMA.solution : type_of% @OMA.S_oeis_a280866.main := by
  refine ⟨distinct,Set.ext fun m => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact pos i
  · intro hm
    change 0 < m at hm
    by_contra miss
    obtain ⟨N,hN⟩ := escapes m
    have never_free {i : ℕ} (hi : N ≤ i) : req i ≠ 1 := by
      intro h
      have hm' : m ∉ seen i := by
        intro hx
        obtain ⟨j, _, hj⟩ := mem_seen.mp hx
        exact miss ⟨j, hj⟩
      exact (hN (i+1) (by omega)).not_ge ((next_spec i).2 ⟨hm, hm', by change req i ∣ m; simp [h]⟩)
    obtain ⟨i,hi,p,hp,hd,fresh⟩ := new_prime N
    have hnew := fresh _ (mem_now i)
    have hx := (next_spec i).1.2.2
    have hR : ¬ p ∣ req i := fun h => hnew (h.trans (need_dvd _ _))
    have hdiv := (hp.coprime_iff_not_dvd.mpr hR).symm.mul_dvd_of_dvd_of_dvd hx hd
    have cand : req i*p ∈ candidates (state i) :=
      ⟨Nat.mul_pos (need_pos _ _) hp.pos,fun h => fresh _ h (dvd_mul_left _ _),dvd_mul_right _ _⟩
    have he := le_antisymm ((next_spec i).2 cand) (Nat.le_of_dvd (pos _) hdiv)
    have hreq := req_after hp hnew he
    have hbig : p < a (i+1) := by
      have hpos : 0 < req i := need_pos (state i).1 (a i)
      have hgt : 1 < req i := by have := never_free hi; omega
      simpa [he] using Nat.mul_lt_mul_of_pos_right hgt hp.pos
    have pmiss : p ∉ seen (i+1) := by
      intro h
      rcases Finset.mem_insert.mp h with heq|hm'
      · exact (Nat.ne_of_lt hbig) heq
      · exact fresh p hm' (dvd_refl _)
    have next' := next_spec (i+1)
    have ep : a (i+1+1) = p := le_antisymm
      (next'.2 ⟨hp.pos, pmiss, by rw [show needed (state (i+1)).1 (state (i+1)).2.1 = p from hreq]⟩)
      (Nat.le_of_dvd (pos _) (hreq ▸ next'.1.2.2))
    exact never_free (i := i+1+1) (by omega) (free_after (i := i+1) (ep ▸ hd))

