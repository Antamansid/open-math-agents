import OMAReductions.R_mo_380680_R1_H1_R1
import Mathlib

open Filter

theorem finite_consistency :
  ∀ (G : Type) [Group G] (S : Finset G) (a b : G →* G)
    (u v : G → G) (z : G) (T : Finset G × ℕ → Finset G),
    (∀ (D : Finset G) (E : Finset (Finset G × ℕ)), ∃ N : Set G,
    1 ∈ N ∧ z ∉ N ∧
    (∀ x ∈ D, ∀ y ∈ D, x ∈ N → y ∈ N → x * y ∈ N) ∧
    (∀ x ∈ D, x ∈ N → x⁻¹ ∈ N ∧ a x ∈ N ∧ b x ∈ N ∧ ∀ g ∈ D, g * x * g⁻¹ ∈ N) ∧
    (∀ s ∈ S, (a (u s))⁻¹ * s ∈ N ∧ a (v s) ∈ N ∧ (b (v s))⁻¹ * s ∈ N) ∧
    ∀ p ∈ E, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ N → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ N}.ncard * p.2 < (T p).card) →
    ∃ (K : Subgroup G) (_ : K.Normal),
    z ∉ K ∧ K ≤ K.comap a ∧ K ≤ K.comap b ∧
    (∀ s ∈ S, (a (u s))⁻¹ * s ∈ K ∧ a (v s) ∈ K ∧ (b (v s))⁻¹ * s ∈ K) ∧
    ∀ p : Finset G × ℕ, (T p).Nonempty ∧
      (∀ x ∈ T p, ∀ y ∈ T p, x⁻¹ * y ∈ K → x = y) ∧
      ∀ s ∈ p.1, {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ K}.ncard * p.2 < (T p).card := by
  classical
  intro G inst S a b u v z T h
  choose N hN using h
  let I := Finset G × Finset (Finset G × ℕ)
  let U := Ultrafilter.of (atTop : Filter I)
  let L : Filter I := U
  have : L.NeBot := Ultrafilter.neBot _
  let M (i : I) := N i.1 i.2
  have memD (x : G) : ∀ᶠ i in L, x ∈ i.1 := by
    apply (eventually_ge_atTop (({x}, ∅) : I)).filter_mono (Ultrafilter.of_le _)
      |>.mono
    exact fun i hi => hi.1 (Finset.mem_singleton_self x)
  have memE (p : Finset G × ℕ) : ∀ᶠ i in L, p ∈ i.2 := by
    apply (eventually_ge_atTop ((∅, {p}) : I)).filter_mono (Ultrafilter.of_le _)
      |>.mono
    exact fun i hi => hi.2 (Finset.mem_singleton_self p)
  let K : Subgroup G := {
    carrier := {x | ∀ᶠ i in L, x ∈ M i}
    one_mem' := Eventually.of_forall fun i => (hN i.1 i.2).1
    mul_mem' := by
      intro x y hx hy
      change ∀ᶠ i in L, x ∈ M i at hx
      change ∀ᶠ i in L, y ∈ M i at hy
      filter_upwards [memD x, memD y, hx, hy] with i dx dy mx my
      exact (hN i.1 i.2).2.2.1 x dx y dy mx my
    inv_mem' := by
      intro x hx
      change ∀ᶠ i in L, x ∈ M i at hx
      filter_upwards [memD x, hx] with i dx mx
      exact ((hN i.1 i.2).2.2.2.1 x dx mx).1 }
  have agree (x : G) : ∀ᶠ i in L, x ∈ M i ↔ x ∈ K := by
    by_cases hx : x ∈ K
    · exact (show ∀ᶠ i in L, x ∈ M i from hx).mono fun _ hi => iff_of_true hi hx
    · have hnot : ∀ᶠ i in L, x ∉ M i := by
        by_contra hn
        exact hx (Ultrafilter.frequently_iff_eventually.mp hn)
      exact hnot.mono fun _ hi => iff_of_false hi hx
  refine ⟨K, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx g
    change ∀ᶠ i in L, x ∈ M i at hx
    filter_upwards [memD x, memD g, hx] with i dx dg mx
    exact ((hN i.1 i.2).2.2.2.1 x dx mx).2.2.2 g dg
  · intro hz
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in L, z ∈ M i from hz).exists
    exact (hN i.1 i.2).2.1 hi
  · intro x hx
    change ∀ᶠ i in L, x ∈ M i at hx
    change ∀ᶠ i in L, a x ∈ M i
    filter_upwards [memD x, hx] with i dx mx
    exact ((hN i.1 i.2).2.2.2.1 x dx mx).2.1
  · intro x hx
    change ∀ᶠ i in L, x ∈ M i at hx
    change ∀ᶠ i in L, b x ∈ M i
    filter_upwards [memD x, hx] with i dx mx
    exact ((hN i.1 i.2).2.2.2.1 x dx mx).2.2.1
  · intro s hs
    have lifts (i : I) := (hN i.1 i.2).2.2.2.2.1 s hs
    exact ⟨Eventually.of_forall fun i => (lifts i).1,
      Eventually.of_forall fun i => (lifts i).2.1, Eventually.of_forall fun i => (lifts i).2.2⟩
  · intro p
    have stage (i : I) (hi : p ∈ i.2) := (hN i.1 i.2).2.2.2.2.2 p hi
    obtain ⟨i, hi⟩ := (memE p).exists
    refine ⟨(stage i hi).1, ?_, ?_⟩
    · intro x hx y hy hk
      obtain ⟨j, hj, hj'⟩ := ((memE p).and (agree (x⁻¹ * y))).exists
      exact (stage j hj).2.1 x hx y hy (hj'.mpr hk)
    · intro s hs
      have hh : ∀ᶠ j in L, ∀ x ∈ T p, ∀ y ∈ T p,
          (s*x)⁻¹ * y ∈ M j ↔ (s*x)⁻¹ * y ∈ K :=
        (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => agree _
      obtain ⟨j, hj, hj'⟩ := ((memE p).and hh).exists
      have he : {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ K} =
          {x ∈ (T p : Set G) | ∀ y ∈ T p, (s * x)⁻¹ * y ∉ M j} := by
        ext x
        exact ⟨fun ⟨hx,h⟩ => ⟨hx,fun y hy e => h y hy ((hj' x hx y hy).mp e)⟩,
          fun ⟨hx,h⟩ => ⟨hx,fun y hy e => h y hy ((hj' x hx y hy).mpr e)⟩⟩
      rw [he]
      exact (stage j hj).2.2 s hs

theorem OMA.solution : OMA.R_mo_380680_R1_H1_R1.H2 := finite_consistency
