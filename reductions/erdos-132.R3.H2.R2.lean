import OMAReductions.R_erdos_132_R3
import Mathlib

/-! Erdős 132 for a circle with one extra point, with no regularity or
convex-position assumption and no restriction on the extra point.

For an off-center extra point, any nonrare distance saturates the bound
of two neighbors in the circle at every vertex, including the extra point.
This forces a rotation of order greater than two and zero first and second
complex power sums. If only one distance is rare, the new row of distances
agrees with an old row with its zero replaced by that distance. Comparing
squared and fourth moments contradicts the triangle inequality.

For a central extra point, failure leaves only the radius and one other
possible chord. Two neighbors at the radius would exclude every fourth
point, and a lone radius edge forces antipodes at distance one radius.

Related work on the regular polygon obstruction and the convex extension:
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
The argument here works directly with the multiplicities and complex moments. -/

namespace OMA.R_erdos_132_R3_H2_R2
open Finset OMA.S_erdos_132
open scoped ComplexConjugate Classical

private theorem paired {x y z : ℂ} (h : y*conj y = z*conj z) (ne : y ≠ z)
    (e : (x-y)*conj (x-y) = (x-z)*conj (x-z)) :
    x*(y*conj y) = conj x*y*z := by
  rw [map_sub,map_sub] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination y*z*e + (x*y-y*z)*h

private theorem chordCover {x y z w : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y*conj y = z*conj z) (hw : y*conj y = w*conj w) (ne : y ≠ z)
    (e : (x-y)*conj (x-y) = (x-z)*conj (x-z))
    (ew : (x-y)*conj (x-y) = (x-w)*conj (x-w)) :
    w = y ∨ w = z := by
  by_cases e' : y = w
  · exact Or.inl e'.symm
  right
  exact mul_left_cancel₀ (mul_ne_zero (show conj x ≠ 0 by simpa using hx) hy)
    ((paired hw e' ew).symm.trans (paired h ne e))

private theorem momentSums {α : Type} (S : Finset α) (f : α → ℂ) (R : ℝ)
    (unit : ∀ x ∈ S, f x*conj (f x) = (R:ℂ))
    (zero : ∑ x ∈ S, f x = 0) (zero2 : ∑ x ∈ S, (f x)^2 = 0) (p : ℂ) :
    let t := p*conj p
    ∑ x ∈ S, (p-f x)*conj (p-f x) = S.card*(t+R) ∧
    ∑ x ∈ S, ((p-f x)*conj (p-f x))^2 = S.card*(t^2+4*t*R+(R:ℂ)^2) := by
  intro t
  have hc : ∑ x ∈ S, conj (f x) = 0 := by rw [← map_sum,zero,map_zero]
  have hc2 : ∑ x ∈ S, (conj (f x))^2 = 0 := by simp_rw [← map_pow]; rw [← map_sum,zero2,map_zero]
  constructor
  · calc
      _ = ∑ x ∈ S, ((t+R)-p*conj (f x)-conj p*f x) := by
        apply sum_congr rfl
        intro x hx
        rw [map_sub]
        unfold t
        linear_combination unit x hx
      _ = _ := by
        rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hc,zero]
        simp [nsmul_eq_mul, mul_add]
  · calc
      _ = ∑ x ∈ S, ((t^2+4*t*R+(R:ℂ)^2) + p^2*(conj (f x))^2 +
            (conj p)^2*(f x)^2 - (2*(t+R)*p)*conj (f x) - (2*(t+R)*conj p)*f x) := by
        apply sum_congr rfl
        intro x hx
        rw [map_sub]
        unfold t
        linear_combination (f x*conj (f x)+R+4*p*conj p-2*p*conj (f x)-2*conj p*f x) * unit x hx
      _ = _ := by
        rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
          ← mul_sum,← mul_sum,← mul_sum,← mul_sum,hc,zero,hc2,zero2]
        simp [nsmul_eq_mul, mul_add]

variable {E : Type} [MetricSpace E]

private theorem atMostTwo (S : Finset E) (f : E → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (nz : ∀ x ∈ S, f x ≠ 0) (R : ℝ) (unit : ∀ x ∈ S, f x*conj (f x) = (R:ℂ))
    (x : E) (hx : f x ≠ 0) (d : ℝ) : (S.filter fun y => dist x y = d).card ≤ 2 := by
  let T := S.filter fun y => dist x y = d
  by_cases h : 1 < T.card
  · obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp h
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    have sub : T ⊆ {y,z} := by
      intro w hw
      obtain ⟨hw,ew⟩ := mem_filter.mp hw
      have g := chordCover hx (nz y hy) ((unit y hy).trans (unit z hz).symm)
        ((unit y hy).trans (unit w hw).symm) (inj.ne hne)
        (by rw [← iso,← iso,ey,ez]) (by rw [← iso,← iso,ey,ew])
      simp only [mem_insert,mem_singleton]
      exact g.imp (fun e => inj e) (fun e => inj e)
    exact (card_le_card sub).trans (by simp [hne])
  · change T.card ≤ 2
    omega

private theorem rotationSum {E : Type} (S : Finset E) (f : E → ℂ) (inj : Function.Injective f)
    (u : ℂ) (hu : u ≠ 0) (rot : ∀ x ∈ S, ∃ y ∈ S, f y = u*f x)
    (j : ℕ) (hj : u^j ≠ 1) : ∑ x ∈ S, (f x)^j = 0 := by
  let T := S.image f
  have sub : T.image (fun z => u*z) ⊆ T := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr (rot x hx)
  have hi : Function.Injective (fun z : ℂ => u*z) := fun _ _ e => mul_left_cancel₀ hu e
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective T hi).ge
  have h : u^j * (∑ z ∈ T, z^j) = ∑ z ∈ T, z^j := by
    calc
      _ = ∑ z ∈ T, (u*z)^j := by simp [mul_pow,mul_sum]
      _ = ∑ z ∈ T.image (fun z => u*z), z^j := (sum_image hi.injOn).symm
      _ = _ := by rw [eq]
  have zero := (mul_eq_zero.mp (show (u^j-1) * (∑ z ∈ T, z^j) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hj)
  unfold T at zero
  rwa [sum_image inj.injOn] at zero

set_option maxHeartbeats 600000 in
private theorem saturated (S : Finset E) (f : E → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (nz : ∀ x ∈ S, f x ≠ 0) (R : ℝ) (unit : ∀ x ∈ S, f x*conj (f x) = (R:ℂ))
    (a : E) (ha : a ∈ S) (d : ℝ) (hd : 0 < d)
    (full : ∀ x ∈ S, (S.filter fun y => dist x y = d).card = 2) :
    (∑ x ∈ S, f x) = 0 ∧ (∑ x ∈ S, (f x)^2) = 0 := by
  obtain ⟨b,hb,c,hc,hne⟩ := one_lt_card.mp ((full a ha).symm ▸ (by decide : 1 < (2:ℕ)))
  obtain ⟨b,hb,hn⟩ : ∃ b ∈ S.filter (fun y => dist a y = d), f b ≠ -f a := by
    by_cases h : f b = -f a
    · exact ⟨c,hc,fun e => hne (inj (h.trans e.symm))⟩
    · exact ⟨b,hb,h⟩
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  let u := f b / f a
  have hu : u ≠ 0 := div_ne_zero (nz b hb) (nz a ha)
  have eu : u*f a = f b := div_mul_cancel₀ _ (nz a ha)
  have no : u ≠ 1 := by
    intro he
    rw [he,one_mul] at eu
    rw [inj eu,dist_self] at eb
    exact hd.ne eb
  have no2 : u^2 ≠ 1 := by
    intro he
    have e := (sq_eq_one_iff.mp he).resolve_left no
    rw [e,neg_one_mul] at eu
    exact hn eu.symm
  have norm : u*conj u = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (nz a ha) (show conj (f a) ≠ 0 by simpa using nz a ha))
    calc
      _ = (u*f a)*conj (u*f a) := by rw [map_mul]; ring
      _ = _ := by rw [eu,unit b hb,one_mul,unit a ha]
  have rot (x : E) (hx : x ∈ S) : ∃ y ∈ S, f y = u*f x := by
    obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (show 1 < (S.filter fun v => dist x v = d).card by rw [full x hx]; decide)
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    have ee (v : E) (hv : v ∈ S) :
        (f v-u*f v)*conj (f v-u*f v) = ((1-u)*conj (1-u))*(R:ℂ) := by
      rw [← unit v hv,map_sub,map_mul,map_sub,map_one]
      ring
    have hw : u*f x*conj (u*f x) = (R:ℂ) := by
      rw [map_mul,← unit x hx,← one_mul (f x*conj (f x)),← norm]
      ring
    have g := chordCover (nz x hx) (nz y hy) ((unit y hy).trans (unit z hz).symm)
      ((unit y hy).trans hw.symm) (inj.ne hyz)
      (by rw [← iso,← iso,ey,ez]) (by rw [← iso,ey,ee x hx,← ee a ha,eu,← iso,eb])
    rcases g with h|h
    · exact ⟨y,hy,h.symm⟩
    · exact ⟨z,hz,h.symm⟩
  exact ⟨by simpa using rotationSum S f inj u hu rot 1 (by simpa using no),
    rotationSum S f inj u hu rot 2 no2⟩

private theorem contradict (k t r d : ℝ) (hk : 4 ≤ k) (ht : 0 ≤ t) (hr : 0 < r)
    (hd : 0 < d) (tri : d ≤ t+r)
    (h2 : k*(t^2+r^2) = k*(r^2+r^2)+d^2)
    (h4 : k*((t^2)^2+4*t^2*r^2+(r^2)^2) =
      k*((r^2)^2+4*r^2*r^2+(r^2)^2)+(d^2)^2) : False := by
  have hh : d^2 * (t^2+5*r^2-d^2) = 0 := by
    linear_combination h4 - (t^2+5*r^2)*h2
  have e := (mul_eq_zero.mp hh).resolve_left (by positivity)
  have he : 2*r ≤ t := by
    apply le_of_mul_le_mul_right _ hr
    nlinarith
  have h : 0 ≤ t^2-r^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hk h, sq_pos_of_pos hr]

private theorem impossible (S : Finset E) (f : E → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (o P : E) (ho : f o = 0) (r : ℝ) (hr : 0 < r) (onC : ∀ x ∈ S, dist x o = r)
    (hk : 4 ≤ S.card) (a : E) (ha : a ∈ S) (d : ℝ) (hd : 0 < d)
    (tri : d ≤ dist P o+r)
    (h2 : ∑ x ∈ S, dist P x ^ 2 = (∑ x ∈ S, dist a x ^ 2) + d^2)
    (h4 : ∑ x ∈ S, (dist P x ^ 2)^2 = (∑ x ∈ S, (dist a x ^ 2)^2) + (d^2)^2)
    (e : ℝ) (he : 0 < e)
    (full : ∀ x ∈ S, (S.filter fun y => dist x y = e).card = 2) : False := by
  have nm (x : E) : f x * conj (f x) = ((dist x o ^ 2 : ℝ):ℂ) := by
    simpa [ho] using (iso x o).symm
  have unit (x : E) (hx : x ∈ S) : f x*conj (f x) = ((r^2:ℝ):ℂ) := by
    rw [nm,onC x hx]
  have nz (x : E) (hx : x ∈ S) : f x ≠ 0 := by
    intro h
    have := unit x hx
    rw [h,zero_mul] at this
    exact (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')) this.symm
  obtain ⟨zero,zero2⟩ := saturated S f inj iso nz (r^2) unit a ha e he full
  have moments (x : E) :
      (∑ y ∈ S, dist x y ^ 2) = S.card*(dist x o^2+r^2) ∧
      (∑ y ∈ S, (dist x y ^ 2)^2) =
        S.card*((dist x o^2)^2+4*dist x o^2*r^2+(r^2)^2) := by
    obtain ⟨h,g⟩ := momentSums S f (r^2) unit zero zero2 (f x)
    constructor <;> apply Complex.ofReal_injective
    · push_cast
      simp_rw [iso]
      rw [h,nm]
      push_cast
      rw [iso x o]
    · push_cast
      simp_rw [iso]
      rw [g,nm]
      push_cast
      rw [iso x o]
  rw [(moments P).1,(moments a).1,onC a ha] at h2
  rw [(moments P).2,(moments a).2,onC a ha] at h4
  exact contradict _ _ _ _ (by exact_mod_cast hk) dist_nonneg hr hd tri h2 h4

private theorem incidence [DecidableEq E] (S : Finset E) (P : E) (hp : P ∉ S) (d : ℝ) (hd : 0 < d) :
    let A := insert P S
    (A.offDiag.filter (fun t => dist t.1 t.2 = d)).card =
    (∑ x ∈ S, (S.filter fun y => dist x y = d).card) +
      2*(S.filter fun y => dist P y = d).card := by
  intro A
  have ed : (A.offDiag.filter (fun t => dist t.1 t.2 = d)) =
      (A ×ˢ A).filter (fun t => dist t.1 t.2 = d) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_offDiag,mem_product]
    by_cases h : x = y
    · simp [h,hd.ne]
    · simp [h,and_assoc]
  rw [ed,card_filter,sum_product]
  dsimp only [A]
  rw [sum_insert hp]
  simp_rw [sum_insert hp]
  rw [dist_self,if_neg hd.ne,zero_add,sum_add_distrib]
  simp_rw [dist_comm _ P,card_filter]
  omega

private theorem heavy [DecidableEq E] (S : Finset E) (P : E) (hp : P ∉ S) (d : ℝ) (hd : 0 < d)
    (bound : ∀ x ∈ insert P S, (S.filter fun y => dist x y = d).card ≤ 2)
    (large : (insert P S).card <
      (((insert P S).offDiag.filter fun t => dist t.1 t.2 = d).card)/2) :
    ∀ x ∈ insert P S, (S.filter fun y => dist x y = d).card = 2 := by
  rw [incidence S P hp d hd,card_insert_of_notMem hp] at large
  let c := fun x => (S.filter fun y => dist x y = d).card
  have hc : ∀ x ∈ S, c x ≤ 2 := fun x hx => bound x (mem_insert_of_mem hx)
  have he : ∑ x ∈ S, c x ≤ ∑ _x ∈ S, (2:ℕ) := sum_le_sum hc
  have hP : c P ≤ 2 := bound P (mem_insert_self _ _)
  have hsum : ∑ _x ∈ S, (2:ℕ) = S.card * 2 := by simp
  change S.card+1 < ((∑ x ∈ S, c x) + 2*c P)/2 at large
  have eq := (sum_eq_sum_iff_of_le hc).mp (by omega)
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · change c x = 2
    omega
  · exact eq x hx

private theorem rows (S : Finset E) (P a : E) (hp : P ∉ S) (ha : a ∈ S)
    (d : ℝ) (hd : 0 < d)
    (counts : ∀ e : ℝ, e ≠ 0 → e ≠ d →
      (S.filter fun y => dist P y = e).card = (S.filter fun y => dist a y = e).card)
    (f : ℝ → ℝ) (h0 : f 0 = 0) :
    ∑ y ∈ S, f (dist P y) = (∑ y ∈ S, f (dist a y)) + f d := by
  let g := fun t => if t = (0:ℝ) then 0 else f t-f d
  let U := S.image (dist P) ∪ S.image (dist a)
  have eval (x : E) (sub : S.image (dist x) ⊆ U) :
      ∑ y ∈ S, g (dist x y) = ∑ t ∈ U, (S.filter fun y => dist x y = t).card • g t := by
    rw [sum_comp]
    apply sum_subset sub
    intro t _ ht
    have he : (S.filter fun y => dist x y = t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact ht (mem_image.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    simp [he]
  have eg : ∑ y ∈ S, g (dist P y) = ∑ y ∈ S, g (dist a y) := by
    rw [eval P subset_union_left,eval a subset_union_right]
    apply sum_congr rfl
    intro t _
    by_cases hz : t = 0
    · simp [g,hz]
    by_cases he : t = d
    · simp [he,g,hd.ne']
    rw [counts t hz he]
  have adjust (x : E) : ∑ y ∈ S, g (dist x y) =
      (∑ y ∈ S, f (dist x y)) - S.card*f d + (if x ∈ S then f d else 0) := by
    have ht (y : E) : g (dist x y) = f (dist x y) - f d + (if x=y then f d else 0) := by
      by_cases h : x=y
      · simp [h,h0,g]
      · simp [h,g,dist_ne_zero.mpr h]
    simp_rw [ht]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  rw [adjust,adjust,if_neg hp,if_pos ha] at eg
  linarith

private theorem present (A : Finset (EuclideanSpace ℝ (Fin 2))) (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (hy : y ∈ A)
    (d : ℝ) (hd : d ≠ 0) (e : dist x y = d) (hn : d ∉ rareDistances A) :
    A.card < ((A.offDiag.filter (fun t => dist t.1 t.2 = d)).card)/2 := by
  have ne : x ≠ y := by intro h; exact hd (e.symm.trans (dist_eq_zero.mpr h))
  have p : (x,y) ∈ A.offDiag := mem_offDiag.mpr (show x ∈ A ∧ y ∈ A ∧ x ≠ y from ⟨hx,hy,ne⟩)
  have q : (y,x) ∈ A.offDiag := mem_offDiag.mpr (show y ∈ A ∧ x ∈ A ∧ y ≠ x from ⟨hy,hx,ne.symm⟩)
  have pos : 1 < (A.offDiag.filter (fun t => dist t.1 t.2 = d)).card := by
    refine one_lt_card.mpr ⟨(x,y),mem_filter.mpr ⟨p,e⟩,(y,x),
      mem_filter.mpr ⟨q,(dist_comm y x).trans e⟩,?_⟩
    exact fun h => ne (congrArg Prod.fst h)
  by_contra! h
  exact hn (mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),p,e⟩,by unfold pairMultiplicity; omega,h⟩)

set_option maxHeartbeats 900000 in
theorem noncentral (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : (EuclideanSpace ℝ (Fin 2))) (hp : P ∉ S) (hk : 4 ≤ S.card)
    (f : (EuclideanSpace ℝ (Fin 2)) → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (o : (EuclideanSpace ℝ (Fin 2))) (ho : f o = 0) (out : P ≠ o)
    (r : ℝ) (hr : 0 < r) (onC : ∀ x ∈ S, dist x o = r) :
    2 ≤ (rareDistances (insert P S)).card := by
  let A := insert P S
  have hP : P ∈ A := mem_insert_self _ _
  have sub : S ⊆ A := subset_insert _ _
  have nz (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) : f x ≠ 0 := by
    intro h
    have e := onC x hx
    rw [inj (h.trans ho.symm),dist_self] at e
    exact hr.ne e
  have unit (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) : f x*conj (f x) = ((r^2:ℝ):ℂ) := by
    simpa [ho,onC x hx] using (iso x o).symm
  have bd (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (t : ℝ) :
      (S.filter fun y => dist x y = t).card ≤ 2 := by
    apply atMostTwo S f inj iso nz (r^2) unit x _ t
    rcases mem_insert.mp hx with e|e
    · exact fun h => out (e.symm.trans (inj (h.trans ho.symm)))
    · exact nz _ e
  by_contra! bad
  have few : (rareDistances A).card ≤ 1 := by change (rareDistances A).card < 2 at bad; omega
  obtain ⟨d,hd,only⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ rareDistances A, t = d := by
    by_cases h : (rareDistances A).Nonempty
    · obtain ⟨d,hd⟩ := h
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
      exact ⟨_,dist_pos.mpr (mem_offDiag.mp hxy).2.2,fun t ht => card_le_one.mp few _ ht _ hd⟩
    · exact ⟨1,one_pos,fun _ ht => (h ⟨_,ht⟩).elim⟩
  have sat (t : ℝ) (h0 : t ≠ 0) (hne : t ≠ d)
      (x y : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (hy : y ∈ A) (he : dist x y = t) :
      ∀ z ∈ A, (S.filter fun w => dist z w = t).card = 2 := by
    have ht : 0 < t := by rw [← he]; exact lt_of_le_of_ne dist_nonneg (by simpa [he] using h0.symm)
    exact heavy S P hp t ht (fun z hz => bd z hz t)
      (present A x y hx hy t h0 he (fun h => hne (only t h)))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have counts (t : ℝ) (h0 : t ≠ 0) (hne : t ≠ d) :
      (S.filter fun y => dist P y = t).card = (S.filter fun y => dist a y = t).card := by
    by_cases h : ∃ x ∈ A, ∃ y ∈ A, dist x y = t
    · obtain ⟨x,hx,y,hy,he⟩ := h
      have hh := sat t h0 hne x y hx hy he
      rw [hh _ hP,hh _ (sub ha)]
    have empty (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) : (S.filter fun y => dist x y = t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact h ⟨x,hx,y,sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    rw [empty P hP,empty a (sub ha)]
  have row := rows S P a hp ha d hd counts
  have tri : d ≤ dist P o+r := by
    have hc := row (fun t => if t=d then 1 else 0) (by simp [hd.ne])
    by_contra! h
    have he : ∀ y ∈ S, dist P y ≠ d := by
      intro y hy
      have g := dist_triangle P o y
      rw [dist_comm o y, onC y hy] at g
      linarith
    have hz : (∑ y ∈ S, if dist P y=d then (1:ℝ) else 0) = 0 :=
      sum_eq_zero fun y hy => if_neg (he y hy)
    simp only [hz,if_true] at hc
    have hpos : 0 ≤ ∑ y ∈ S, if dist a y=d then (1:ℝ) else 0 :=
      sum_nonneg fun _ _ => by split <;> norm_num
    linarith
  obtain ⟨v,hv,nev⟩ : ∃ v ∈ S, dist P v ≠ d := by
    by_contra! all
    have h := bd P hP d
    rw [filter_true_of_mem all] at h
    omega
  have he : 0 < dist P v := dist_pos.mpr (by intro h; exact hp (h.symm ▸ hv))
  exact impossible S f inj iso o P ho r hr onC hk a ha d hd tri
    (row (fun t => t^2) (by norm_num)) (row (fun t => (t^2)^2) (by norm_num))
    (dist P v) he (fun x hx => sat _ he.ne' nev P v hP (sub hv) rfl x (sub hx))

private theorem anti {X Y : ℂ} {r : ℝ} (h : X = -Y) (hy : Y*conj Y = (r:ℂ)^2) :
    (X-Y)*conj (X-Y) = 4*(r:ℂ)^2 := by
  rw [h,map_sub,map_neg,← hy]
  ring

set_option maxHeartbeats 900000 in
private theorem noFork (S : Finset E) (hk : 4 ≤ S.card)
    (f : E → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (r d : ℝ) (hr : 0 < r) (unit : ∀ x ∈ S, f x*conj (f x) = (r:ℂ)^2)
    (nz : ∀ x ∈ S, f x ≠ 0)
    (two : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r ∨ dist x y = d)
    (x y z : E) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ey : dist x y = r) (ez : dist x z = r) (ne : y ≠ z) : False := by
  have nr : (0:ℂ) ≠ (r:ℂ)^2 := (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')).symm
  have hw : (f x-f y)*conj (f x-f y) = (r:ℂ)^2 := by rw [← iso,ey]
  have hxy : f x-f y ≠ f y := by
    intro e
    have a : f x = f y + f y := sub_eq_iff_eq_add.mp e
    have h := unit x hx
    rw [a,map_add] at h
    apply nr
    linear_combination (4/3:ℂ)*unit y hy - (1/3:ℂ)*h
  have link : f x-f y = f z := by
    have ht := chordCover (nz x hx) (nz y hy) ((unit y hy).trans (unit z hz).symm)
      ((unit y hy).trans hw.symm) (inj.ne ne)
      (by rw [← iso,← iso,ey,ez]) (by rw [sub_sub_cancel,hw,unit y hy])
    exact ht.resolve_left hxy
  have add : f x = f y+f z := by rw [← link]; ring
  have g : (f y-f z)*conj (f y-f z) = 3*(r:ℂ)^2 := by
    have h := unit x hx
    rw [add,map_add] at h
    rw [map_sub]
    linear_combination 2*unit y hy + 2*unit z hz - h
  have eqd : (d:ℂ)^2 = 3*(r:ℂ)^2 := by
    rw [← iso] at g
    rcases two y hy z hz ne with h|h
    · rw [h] at g
      exfalso
      apply nr
      linear_combination (1/2:ℂ)*g
    · rwa [h] at g
  have aux (a b : E) (ha : a ∈ S) (hb : b ∈ S) (e : f a = -f b) : False := by
    have hne : a ≠ b := by
      intro eq
      rw [eq] at e
      apply nz b hb
      linear_combination (1/2:ℂ)*e
    have h := anti e (unit b hb)
    rw [← iso] at h
    rcases two a ha b hb hne with e|e
    · rw [e] at h
      apply nr
      linear_combination (1/3:ℂ)*h
    · rw [e,eqd] at h
      apply nr
      linear_combination h
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ S, w ∉ ({x,y,z} : Finset E) := by
    by_contra! h
    have hle := card_le_card (show S ⊆ {x,y,z} from fun i => h i)
    have h1 := card_insert_le x ({y,z} : Finset E)
    have h2 := card_insert_le y ({z} : Finset E)
    rw [card_singleton] at h2
    omega
  simp only [mem_insert,mem_singleton,not_or] at hn
  rcases two x hx w hw (Ne.symm hn.1) with e|e
  · have g := chordCover (nz x hx) (nz y hy) ((unit y hy).trans (unit z hz).symm)
      ((unit y hy).trans (unit w hw).symm) (inj.ne ne)
      (by rw [← iso,← iso,ey,ez]) (by rw [← iso,← iso,ey,e])
    exact g.elim (fun h => hn.2.1 (inj h)) (fun h => hn.2.2 (inj h))
  · have other (v : E) (hv : v ∈ S) (ev : dist x v = r) :
        (f x - -f v)*conj (f x - -f v) = 3*(r:ℂ)^2 := by
      have g := iso x v
      rw [ev,map_sub] at g
      rw [map_sub,map_neg]
      linear_combination 2*unit x hx + 2*unit v hv + g
    have negunit (v : E) (hv : v ∈ S) : (-f v)*conj (-f v) = (r:ℂ)^2 := by
      rw [map_neg,neg_mul_neg,unit v hv]
    have g := chordCover (nz x hx) (neg_ne_zero.mpr (nz y hy))
      ((negunit y hy).trans (negunit z hz).symm)
      ((negunit y hy).trans (unit w hw).symm) (neg_injective.ne (inj.ne ne))
      ((other y hy ey).trans (other z hz ez).symm) (by rw [other y hy ey,← iso,e,eqd])
    exact g.elim (aux w y hw hy) (aux w z hw hz)

set_option maxHeartbeats 1000000 in
theorem central (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : (EuclideanSpace ℝ (Fin 2))) (hp : P ∉ S) (hk : 4 ≤ S.card)
    (f : (EuclideanSpace ℝ (Fin 2)) → ℂ) (inj : Function.Injective f)
    (iso : ∀ x y, ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y))
    (ho : f P = 0) (r : ℝ) (hr : 0 < r) (onC : ∀ x ∈ S, dist x P = r) :
    2 ≤ (rareDistances (insert P S)).card := by
  let A := insert P S
  have sub : S ⊆ A := subset_insert _ _
  have nz (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) : f x ≠ 0 :=
    fun h => hp ((inj (h.trans ho.symm)) ▸ hx)
  have unit (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) : f x*conj (f x) = (r:ℂ)^2 := by
    simpa [ho,onC x hx] using (iso x P).symm
  have bd (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) (t : ℝ) :
      (S.filter fun y => dist x y = t).card ≤ 2 :=
    atMostTwo S f inj iso nz (r^2) (fun v hv => by rw [unit v hv,Complex.ofReal_pow]) x (nz x hx) t
  by_contra! bad
  have few : (rareDistances A).card ≤ 1 := by change (rareDistances A).card < 2 at bad; omega
  obtain ⟨d,only⟩ : ∃ d : ℝ, ∀ t ∈ rareDistances A, t = d := by
    by_cases h : (rareDistances A).Nonempty
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun _ ht => card_le_one.mp few _ ht _ hd⟩
    · exact ⟨0,fun _ ht => (h ⟨_,ht⟩).elim⟩
  have two (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ S) (hne : x ≠ y) :
      dist x y = r ∨ dist x y = d := by
    by_contra! h
    let t := dist x y
    have ht : 0 < t := dist_pos.mpr hne
    have large := present A x y (sub hx) (sub hy) t ht.ne' rfl (fun hh => h.2 (only _ hh))
    have no : (S.filter fun z => dist P z = t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      rw [dist_comm,onC z hz] at e
      exact h.1 e.symm
    have hb := sum_le_sum (s:=S) (fun z hz => bd z hz t)
    rw [sum_const,smul_eq_mul] at hb
    unfold A at large
    rw [incidence S P hp t ht,card_insert_of_notMem hp,no,card_empty] at large
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy,ey⟩ : ∃ y ∈ S, dist x y = r := by
    by_contra! no
    have sb : S.erase x ⊆ S.filter (fun y => dist x y = d) := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨hy,(two x hx y hy hne.symm).resolve_left (no y hy)⟩
    have := (card_le_card sb).trans (bd x hx d)
    have hc := card_erase_add_one hx
    omega
  have ne : y ≠ x := fun e => hr.ne (by simpa [e] using ey)
  have hc := card_erase_add_one hx
  have hc' := card_erase_add_one (mem_erase.mpr ⟨ne,hy⟩)
  obtain ⟨z,hz,w,hw,hzw⟩ := one_lt_card.mp (show 1 < ((S.erase x).erase y).card by omega)
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  obtain ⟨hwy,hw⟩ := mem_erase.mp hw
  obtain ⟨hwx,hw⟩ := mem_erase.mp hw
  have other (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ S) (hvx : v ≠ x) (hvy : v ≠ y) :
      dist x v = d ∧ dist y v = d := by
    refine ⟨(two x hx v hv hvx.symm).resolve_left ?_,(two y hy v hv hvy.symm).resolve_left ?_⟩
    · exact fun g => noFork S hk f inj iso r d hr unit nz two x y v hx hy hv ey g hvy.symm
    · exact fun g => noFork S hk f inj iso r d hr unit nz two y x v hy hx hv
        ((dist_comm y x).trans ey) g hvx.symm
  obtain ⟨exz,eyz⟩ := other z hz hzx hzy
  obtain ⟨exw,eyw⟩ := other w hw hwx hwy
  have sq (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ S) (e : dist v z = dist v w) : f v^2 = f z*f w := by
    have hh := paired ((unit z hz).trans (unit w hw).symm) (inj.ne hzw)
      (x:=f v) (by rw [← iso,← iso,e])
    rw [unit z hz,← unit v hv] at hh
    apply mul_left_cancel₀ (show conj (f v) ≠ 0 by simpa using nz v hv)
    linear_combination hh
  have eq := (sq x hx (exz.trans exw.symm)).trans (sq y hy (eyz.trans eyw.symm)).symm
  have hanti := (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left (inj.ne ne.symm)
  have h := anti hanti (unit y hy)
  rw [← iso,ey] at h
  have hh : (r:ℂ)^2 = 0 := by linear_combination -(1/3:ℂ)*h
  exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) hh

theorem circle_plus_one (A : Finset (EuclideanSpace ℝ (Fin 2))) (hk : 5 ≤ A.card)
    (P : EuclideanSpace ℝ (Fin 2)) (hp : P ∈ A)
    (o : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r)
    (onC : ∀ x ∈ A.erase P, dist x o = r) :
    2 ≤ (rareDistances A).card := by
  let f := fun x : EuclideanSpace ℝ (Fin 2) => Complex.mk (x 0-o 0) (x 1-o 1)
  have ho : f o = 0 := by apply Complex.ext <;> simp [f]
  have inj : Function.Injective f := by
    intro x y he
    have h0 := congrArg Complex.re he
    have h1 := congrArg Complex.im he
    dsimp only [f] at h0 h1
    ext i
    fin_cases i
    · exact sub_left_inj.mp h0
    · exact sub_left_inj.mp h1
  have iso (x y : EuclideanSpace ℝ (Fin 2)) :
      ((dist x y:ℝ):ℂ)^2 = (f x-f y)*conj (f x-f y) := by
    rw [Complex.mul_conj,← Complex.ofReal_pow]
    apply congrArg Complex.ofReal
    simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,
      Complex.normSq_apply,f,Complex.sub_re,Complex.sub_im]
    ring
  have hS : 4 ≤ (A.erase P).card := by have := card_erase_add_one hp; omega
  suffices 2 ≤ (rareDistances (insert P (A.erase P))).card by
    rwa [insert_erase hp] at this
  by_cases e : P = o
  · subst o
    exact central _ _ (notMem_erase _ _) hS f inj iso ho r hr onC
  · exact noncentral _ _ (notMem_erase _ _) hS f inj iso o ho e r hr onC

/-- Only configurations with no circle containing all but at most one point. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    (∀ P ∈ A, ∀ o : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, 0 < r →
      ∃ x ∈ A.erase P, dist x o ≠ r) → 2 ≤ (rareDistances A).card

/-- The uniform large-set assertion, independent of the finite range. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n → M ≤ (rareDistances A).card

theorem main : H1 → H2 → OMA.R_erdos_132_R3.H2 := by
  intro small large
  refine ⟨?_,large⟩
  intro A hA
  by_cases h : ∃ P ∈ A, ∃ o : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ A.erase P, dist x o = r
  · obtain ⟨P,hP,o,r,hr,hC⟩ := h
    exact circle_plus_one A hA P hP o r hr hC
  · push Not at h
    exact small A hA h

end OMA.R_erdos_132_R3_H2_R2
