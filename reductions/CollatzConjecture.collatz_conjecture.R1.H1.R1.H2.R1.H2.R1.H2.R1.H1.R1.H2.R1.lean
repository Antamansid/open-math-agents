import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Distinct odd iterates permit a telescoping correction. Repetitions give
a periodic point at or above the starting value. The other branch now uses
a bound growing only linearly in the number of odd steps after taking sixth
powers, in place of the previous exponential correction. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open CollatzConjecture

/-- Finite budget for an injective prefix staying above its initial value. -/
def H1 : Prop :=
  ∀ n t : ℕ, 2 ≤ n → (∀ i ≤ t, n ≤ collatzStep^[i] n) →
    Set.InjOn (fun i => collatzStep^[i] n) (Set.Iio t) →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n%2=0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n%2=1)).card
    (n-1)*(2^e)^6 ≤ (n-1+2*o)*(3^o)^6

/-- Boundedness of the set of periodic points, without classifying small cycles. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m k : ℕ, B ≤ m → 0 < k → collatzStep^[k] m ≠ m

/-- Exclude distinct high prefixes in the given classes with this narrow deficit. -/
def H3 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧ ∀ n t : ℕ, M ≤ n → let L := ([1583,1863,1895,1951,2119,2151,2367,2407,2459,2535,2671,2751,2919,3007,3071,3099,3175,3391,3431,3631,3999] : List ℕ); n % 8192 ∈ L →
  Nat.testBit 0xdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddbbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5df515b1bd75ddffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fef8a6d8cedae8c6aefa8ad8debaeedeeadaaac6de5aeec0eefaead8fec2aec6d77fffff7fff3ffb5f7d3fff57ffffff36ff1fff5f3ff7df777f3ff75fffff7f7f6157636f7c536c676d7463577d456c6f5d776f756d55636f2d7760777d756c79ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fffaf55d8dbdf14db19db5d18d5df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd8abbea2b637aebbb7bab6aab1b796bbb03bbebab63fb0abb1b7be29b633b6ba311b796bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab504c404c5040505c400c4c5c500c504c50404c0c5000505c104c5c4050004c5c4101303140014170413171014001317141310131410141710031317140314131bbb03bbebab63fb0abb1b7be29b633b6ba31abbea2b637aebbb7bab6aab1b796c6de5aeec0eefaead8fec2aec6def8a6d8cedae8c6aefa8ad8debaeedeeadaaa00a0b82098b880a00098b8a0988098a080a0b8801898b8a018a098a0809818a0df515b1bd75ddbdd5b5558dbcb5dd81ddf5d5b1fd855d8dbdf14db19db5d18d5282e08262e202800262e282620262820282e2006262e280628262820260628001014001317141310131410141710031317140314131410130314001417041317ffaf9ffbefbbbf9ffbafffffbfbbbfffffbfff9ffdafbe9fffabffffff9b7f8fc500c504c50404c0c5000505c104c5c4050004c5c504c404c5040505c400c4c5bfff9ffdafbe9fffabffffff9b7f8fffaf9ffbefbbbf9ffbafffffbfbbbfffff (256*L.idxOf (n%8192)+n%2097152/8192) = true →
  (∀ s ≤ t, n ≤ collatzStep^[s] n) → Set.InjOn (fun i => collatzStep^[i] n) (Set.Iio t) →
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] n%2=0)).card
  let o := ((Finset.range t).filter (fun i => collatzStep^[i] n%2=1)).card
  190537≤o → 301994≤e → 492531≤t → 176251*o<111202*e →
  79335*e<125743*o → 3^o<2^e → (n-1)*(2^e)^6 ≤ (n-1+2*o)*(3^o)^6 → False

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro h ⟨B,hB⟩ ⟨M,hM,h₃⟩
  refine ⟨max B M,by omega,?_⟩
  intro n t hn L hL hbit hmin e o ho he ht hlo hhi hratio _
  have unique (i j : ℕ) (hi : i < t) (hij : i < j)
      (heq : collatzStep^[i] n = collatzStep^[j] n) : False := by
    apply hB (collatzStep^[i] n) (j-i) (by have := hmin i hi.le; omega) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have inj : Set.InjOn (fun i => collatzStep^[i] n) (Set.Iio t) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (unique i j hi hij heq).elim
    · exact hij
    · exact (unique j i hj hij heq.symm).elim
  exact h₃ n t (by omega) hL hbit hmin inj ho he ht hlo hhi hratio (h n t (by omega) hmin inj)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
