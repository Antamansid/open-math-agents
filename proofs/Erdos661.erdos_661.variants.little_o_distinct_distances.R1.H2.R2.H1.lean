import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R2
import Mathlib
/-! Finite grid certificates for the planar distinct distance number.
Rounding has squared-length error at most 8BM on each edge. Conversely,
if all sufficiently fine mesh tests fail, take a convergent subsequence
of the scaled arrays. Separation persists, and any fixed selection of
distinct limiting distances survives the vanishing tolerance 16B/M. -/
namespace PlaneTest
open Finset Filter
open scoped Classical
abbrev E := EuclideanSpace ℝ (Fin 2)
def W {k : ℕ} (u : Fin k → Fin 2 → ℤ) (i j : Fin k) : ℤ :=
  (u i 0-u j 0)^2 + (u i 1-u j 1)^2

def Test (k d B M : ℕ) : Prop :=
  ∀ u : Fin k → Fin 2 → ℤ,
  (∀ i t, |u i t| ≤ (B:ℤ)*M) →
  (∀ i j, i ≠ j → (M:ℤ)^2 ≤ B * W u i j) →
  ∃ e : Fin d → Fin k × Fin k, (∀ a, (e a).1 ≠ (e a).2) ∧
    ∀ a b, a ≠ b → (16:ℤ)*B*M < |W u (e a).1 (e a).2 - W u (e b).1 (e b).2|

theorem sq (x y : E) :
    dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_succ,Real.dist_eq,sq_abs]

theorem aspect {k : ℕ} (x : Fin k → E) (inj : Function.Injective x) :
    ∃ B : ℕ, 1 ≤ B ∧ (∀ i t, |x i t| + 1 ≤ B) ∧
      ∀ i j, i ≠ j → 2 ≤ (B : ℝ) * dist (x i) (x j)^2 := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun it : Fin k × Fin 2 => |x it.1 it.2| + 1)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin k × Fin k =>
    2 / dist (x ij.1) (x ij.2)^2)).bddAbove
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (max r s))
  have lr : r ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB.le)
  have ls : s ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB.le)
  refine ⟨B,by exact_mod_cast ((le_max_left _ _).trans hB.le : (1:ℝ) ≤ B),?_,?_⟩
  · intro i t
    exact (hr (Set.mem_range_self (i,t))).trans lr
  · intro i j h
    have pos := dist_pos.mpr (inj.ne h)
    exact (div_le_iff₀ (by positivity : 0 < dist (x i) (x j)^2)).mp
      ((hs (Set.mem_range_self (i,j))).trans ls)

theorem oneAxis {B M : ℝ} (_hb : 1 ≤ B) (hm : 1 ≤ M) (x y : ℝ)
    (hx : |x|+1 ≤ B) (hy : |y|+1 ≤ B) :
    |(⌊M*x⌋ : ℝ)| ≤ B*M ∧
    |((⌊M*x⌋ : ℝ) - ⌊M*y⌋)^2 - M^2*(x-y)^2| ≤ 4*B*M := by
  have pm : 0 ≤ M := by linarith
  have p := Int.floor_le (M*x)
  have q := Int.lt_floor_add_one (M*x)
  have r := Int.floor_le (M*y)
  have s := Int.lt_floor_add_one (M*y)
  have h1 := mul_le_mul_of_nonneg_left hx pm
  have h2 := mul_le_mul_of_nonneg_left hy pm
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self x) pm
  have h4 := mul_le_mul_of_nonneg_left (neg_le_abs x) pm
  have h5 := mul_le_mul_of_nonneg_left (le_abs_self y) pm
  have h6 := mul_le_mul_of_nonneg_left (neg_le_abs y) pm
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [← mul_pow, sq_sub_sq,abs_mul]
  have h : |(⌊M*x⌋ : ℝ) - ⌊M*y⌋ - M*(x-y)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have l : |(⌊M*x⌋ : ℝ) - ⌊M*y⌋ + M*(x-y)| ≤ 4*B*M := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [one_mul,mul_comm] using mul_le_mul l h (abs_nonneg _) (by nlinarith : 0 ≤ 4*B*M)
theorem fromGrids (k d : ℕ)
    (test : ∀ B : ℕ, 1 ≤ B → ∃ M : ℕ, 16*B^2 ≤ M ∧ Test k d B M) :
    d ≤ minimalDistinctDistances E k := by
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq E k
  obtain ⟨s,hs,eq⟩ : ∃ s : Finset E, s.card = k ∧ distinctDistances s = minimalDistinctDistances E k :=
    Nat.sInf_mem (s := {n : ℕ | ∃ s : Finset E, s.card = k ∧ distinctDistances s = n})
      ⟨_,S,hS,rfl⟩
  let f := (s.equivFinOfCardEq hs).symm
  let x (i : Fin k) : E := f i
  have inj : Function.Injective x := fun _ _ he => f.injective (Subtype.ext he)
  obtain ⟨B,hb,bounds,sep⟩ := aspect x inj
  obtain ⟨M,hm,useIt⟩ := test B hb
  have br : (1:ℝ) ≤ B := by exact_mod_cast hb
  have mr : (16:ℝ)*B^2 ≤ M := by exact_mod_cast hm
  have mp : (1:ℝ) ≤ M := by nlinarith
  let u (i : Fin k) (t : Fin 2) : ℤ := ⌊(M:ℝ)*x i t⌋
  have bd (i : Fin k) (t : Fin 2) : |u i t| ≤ (B:ℤ)*M := by
    have := (oneAxis br mp _ _ (bounds i t) (bounds i t)).1
    unfold u
    exact_mod_cast this
  have err (i j : Fin k) :
      |(W u i j : ℝ) - M^2*dist (x i) (x j)^2| ≤ 8*(B : ℝ)*M := by
    rw [sq,W]
    push_cast
    unfold u
    obtain ⟨hl,hu⟩ := abs_le.mp (oneAxis br mp _ _ (bounds i 0) (bounds j 0)).2
    obtain ⟨hl',hu'⟩ := abs_le.mp (oneAxis br mp _ _ (bounds i 1) (bounds j 1)).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have far (i j : Fin k) (ne : i ≠ j) : (M : ℤ)^2 ≤ B * W u i j := by
    have he := (abs_le.mp (err i j)).1
    have hs' := sep i j ne
    have h : (M : ℝ)^2 ≤ B * (W u i j : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (B : ℝ) by positivity),
        mul_le_mul_of_nonneg_left hs' (sq_nonneg (M : ℝ)),
        mul_le_mul_of_nonneg_left mr (show 0 ≤ (M : ℝ) by positivity),
        sq_nonneg (M : ℝ)]
    exact_mod_cast h
  obtain ⟨e,good,gaps⟩ := useIt u bd far
  let key (a : Fin d) : distanceSet s :=
    ⟨dist (x (e a).1) (x (e a).2),mem_image.mpr
      ⟨(x (e a).1,x (e a).2),mem_offDiag.mpr
        ⟨(f _).property,(f _).property,inj.ne (good a)⟩,rfl⟩⟩
  have uniq : Function.Injective key := by
    intro a b same
    have ed : dist (x (e a).1) (x (e a).2) = dist (x (e b).1) (x (e b).2) :=
      congrArg Subtype.val same
    by_contra ne
    have gap : (16:ℝ)*B*M < |(W u (e a).1 (e a).2 : ℝ) - (W u (e b).1 (e b).2 : ℝ)| := by
      exact_mod_cast gaps a b ne
    have aa := abs_le.mp (err (e a).1 (e a).2)
    have bb := abs_le.mp (err (e b).1 (e b).2)
    rw [ed] at aa
    exact not_le_of_gt gap (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [← eq,distinctDistances]
  simpa using Fintype.card_le_of_injective key uniq
def L {k : ℕ} (u : Fin k → Fin 2 → ℝ) (i j : Fin k) : ℝ :=
  (u i 0-u j 0)^2 + (u i 1-u j 1)^2

theorem lengths {k d : ℕ} (bound : d ≤ minimalDistinctDistances E k)
    (u : Fin k → Fin 2 → ℝ) (sep : ∀ i j, i ≠ j → 0 < L u i j) :
    ∃ e : Fin d → Fin k × Fin k, (∀ a, (e a).1 ≠ (e a).2) ∧
      ∀ a b, a ≠ b → L u (e a).1 (e a).2 ≠ L u (e b).1 (e b).2 := by
  let x (i : Fin k) : E := WithLp.toLp 2 (u i)
  have link (i j : Fin k) : L u i j = dist (x i) (x j)^2 := (sq (x i) (x j)).symm
  have inj : Function.Injective x := by
    intro i j he
    by_contra h
    have := sep i j h
    rw [link,he,dist_self] at this
    norm_num at this
  let s := univ.image x
  have card : s.card = k := by simp [s,card_image_of_injective _ inj]
  have low : minimalDistinctDistances E k ≤ distinctDistances s :=
    Nat.sInf_le (s := {n : ℕ | ∃ s : Finset E, s.card = k ∧ distinctDistances s = n})
      ⟨s,card,rfl⟩
  have hcard : Fintype.card (Fin d) ≤ Fintype.card (distanceSet s) := by
    simpa [distinctDistances] using bound.trans low
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have pick (a : Fin d) : ∃ i j : Fin k, i ≠ j ∧ dist (x i) (x j) = (f a).val := by
    obtain ⟨⟨y,z⟩,hp,he⟩ := mem_image.mp (f a).property
    obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hp
    dsimp at hy hz hne he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨i,j,fun hh => hne (congrArg x hh),he⟩
  choose i j ne eq using pick
  refine ⟨fun a => (i a,j a),ne,?_⟩
  intro a b hn he
  apply hn
  apply f.injective
  apply Subtype.ext
  rw [← eq,← eq]
  change L u (i a) (j a) = L u (i b) (j b) at he
  rw [link,link] at he
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

theorem toGrids (k d : ℕ) (bound : d ≤ minimalDistinctDistances E k) (B : ℕ) (hb : 1 ≤ B) :
    ∃ M : ℕ, 16*B^2 ≤ M ∧ Test k d B M := by
  by_contra fail
  let m (l : ℕ) := 16*B^2+l
  have mp (l : ℕ) : 0 < (m l : ℝ) := by unfold m; positivity
  have bad (l : ℕ) : ¬ Test k d B (m l) := fun h => fail ⟨m l,Nat.le_add_right _ _,h⟩
  unfold Test at bad
  push Not at bad
  choose u bd sep nogap using bad
  let x (l : ℕ) (i : Fin k) (s : Fin 2) := (u l i s : ℝ) / m l
  let box : Set (Fin k → Fin 2 → ℝ) :=
    Set.Icc (fun _ _ => -(B:ℝ)) (fun _ _ => (B:ℝ))
  have stay (l : ℕ) : x l ∈ box := by
    have localBound (i : Fin k) (s : Fin 2) : |x l i s| ≤ (B:ℝ) := by
      unfold x
      rw [abs_div,abs_of_pos (mp l),div_le_iff₀ (mp l)]
      exact_mod_cast bd l i s
    exact ⟨fun i s => (abs_le.mp (localBound i s)).1,fun i s => (abs_le.mp (localBound i s)).2⟩
  obtain ⟨y,_,φ,incr,lim⟩ := (show IsCompact box from isCompact_Icc).tendsto_subseq stay
  have co (i : Fin k) (s : Fin 2) : Tendsto (fun n => x (φ n) i s) atTop (nhds (y i s)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) s
  have ld (i j : Fin k) :
      Tendsto (fun n => L (x (φ n)) i j) atTop (nhds (L y i j)) :=
    (((co i 0).sub (co j 0)).pow 2).add (((co i 1).sub (co j 1)).pow 2)
  have scale (l : ℕ) (i j : Fin k) :
      L (x l) i j = (W (u l) i j : ℝ)/(m l : ℝ)^2 := by
    unfold L W x
    push_cast
    rw [← sub_div,← sub_div,div_pow,div_pow,← add_div]
  have distinct (i j : Fin k) (hne : i ≠ j) : 0 < L y i j := by
    have le : 1 ≤ (B : ℝ)*L y i j := by
      apply ge_of_tendsto ((ld i j).const_mul (B : ℝ))
      apply Eventually.of_forall
      intro l
      rw [scale,← mul_div_assoc,le_div_iff₀ (pow_pos (mp _) 2),one_mul]
      exact_mod_cast sep (φ l) i j hne
    by_contra! h
    nlinarith
  obtain ⟨e,good,gaps⟩ := lengths bound y distinct
  have mt : Tendsto (fun l => (m (φ l) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun l => Nat.le_add_left _ _) incr.tendsto_atTop
  have drop : Tendsto (fun l => 16*(B:ℝ)/(m (φ l):ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop mt
  have separate : ∀ᶠ l in atTop, ∀ a b, a ≠ b →
      16*(B:ℝ)/(m (φ l):ℝ) <
        |L (x (φ l)) (e a).1 (e a).2 - L (x (φ l)) (e b).1 (e b).2| := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    by_cases h : a=b
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (drop.eventually_lt ((ld (e a).1 (e a).2).sub (ld (e b).1 (e b).2)).abs
      (abs_pos.mpr (sub_ne_zero.mpr (gaps a b h)))).mono (fun _ he _ => he)
  obtain ⟨l,hl⟩ := separate.exists
  obtain ⟨a,b,ne,le⟩ := nogap (φ l) e good
  have lt := hl a b ne
  have pos := mp (φ l)
  rw [scale,scale,← sub_div,abs_div,abs_of_pos (pow_pos pos 2),lt_div_iff₀ (pow_pos pos 2)] at lt
  have e1 : 16*(B:ℝ)/(m (φ l):ℝ)*(m (φ l):ℝ)^2 = 16*B*m (φ l) := by field_simp
  rw [e1] at lt
  exact (not_le_of_gt lt) (by exact_mod_cast le)

theorem equivalence (k d : ℕ) :
    d ≤ minimalDistinctDistances E k ↔ ∀ B : ℕ, 1 ≤ B → ∃ M : ℕ, 16*B^2 ≤ M ∧ Test k d B M :=
  ⟨toGrids k d,fromGrids k d⟩

end PlaneTest

theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R2.H1 :=
  PlaneTest.equivalence

