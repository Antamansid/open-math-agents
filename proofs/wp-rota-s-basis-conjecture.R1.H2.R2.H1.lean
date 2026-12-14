import OMAReductions.R_wp_rota_s_basis_conjecture_R1_H2_R2
import Mathlib
/-!
A finite proof of the known rank-three case of Rota's basis conjecture (Chan, 1995).
Use two symmetric exchanges to put the rows in a standard form. Label the
nine points 0,...,8. Codes abc stand for triples, with a leading zero omitted.
The proof of conflict below records only ordinary exchange instances and
forbidden partitions, followed by propositional deductions. The deduction
order was found by CaDiCaL with LRAT output. No solver is required to check it.
-/
namespace RankThree
open Finset

abbrev Label := Fin 9

def digit (x : ℕ) (i : Fin 3) : Label :=
  Fin.ofNat 9 (x / 10^(2-i.val) % 10)

def tr (x : ℕ) : Finset Label := {digit x 0,digit x 1,digit x 2}
def row (i : Fin 3) : Finset Label := ![tr 12,tr 345,tr 678] i

def Exchange (P : Finset Label → Prop) : Prop :=
  ∀ A B, P A → P B → ∀ x ∈ A \ B, ∃ y ∈ B \ A, P (insert y (A.erase x))

lemma ex2 (P : Finset Label → Prop) (ex : Exchange P) (a b c d : ℕ) (x : Label)
    (hx : x ∈ tr a \ tr b)
    (ok : ∀ y ∈ tr b \ tr a,
      insert y ((tr a).erase x) = tr c ∨ insert y ((tr a).erase x) = tr d) :
    P (tr a) → P (tr b) → (¬ P (tr c)) → (¬ P (tr d)) → False := by
  intro ha hb hc hd
  obtain ⟨y,hy,h⟩ := ex _ _ ha hb x hx
  rcases ok y hy with he|he
  · exact hc (he ▸ h)
  · exact hd (he ▸ h)

lemma ex3 (P : Finset Label → Prop) (ex : Exchange P) (a b c d e : ℕ) (x : Label)
    (hx : x ∈ tr a \ tr b)
    (ok : ∀ y ∈ tr b \ tr a,
      insert y ((tr a).erase x) = tr c ∨ insert y ((tr a).erase x) = tr d ∨
      insert y ((tr a).erase x) = tr e) :
    P (tr a) → P (tr b) → (¬ P (tr c)) → (¬ P (tr d)) → (¬ P (tr e)) → False := by
  intro ha hb hc hd he
  obtain ⟨y,hy,h⟩ := ex _ _ ha hb x hx
  rcases ok y hy with h'|h'|h'
  · exact hc (h' ▸ h)
  · exact hd (h' ▸ h)
  · exact he (h' ▸ h)

def spansRows (a b c : ℕ) := ∀ i : Fin 3,
  ({digit a i,digit b i,digit c i} : Finset Label) = row i

instance (a b c : ℕ) : Decidable (spansRows a b c) := by unfold spansRows; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem conflict (P : Finset Label → Prop) (exch : Exchange P)
    (b345 : P (tr 345)) (b678 : P (tr 678))
    (b13 : P (tr 13)) (b245 : P (tr 245)) (b36 : P (tr 36)) (b178 : P (tr 178))
    (bad : ∀ a b c, spansRows a b c → P (tr a) → P (tr b) → P (tr c) → False) : False := by
  have h3 := bad 38 146 257 (by decide +kernel)
  have h4 := bad 38 147 256 (by decide +kernel)
  have h5 := bad 36 148 257 (by decide +kernel)
  have h6 := bad 36 147 258 (by decide +kernel)
  have h7 := bad 37 148 256 (by decide +kernel)
  have h8 := bad 37 146 258 (by decide +kernel)
  have h9 := bad 38 156 247 (by decide +kernel)
  have h10 := bad 38 157 246 (by decide +kernel)
  have h11 := bad 36 158 247 (by decide +kernel)
  have h12 := bad 36 157 248 (by decide +kernel)
  have h13 := bad 37 158 246 (by decide +kernel)
  have h14 := bad 37 156 248 (by decide +kernel)
  have h15 := bad 48 137 256 (by decide +kernel)
  have h16 := bad 46 138 257 (by decide +kernel)
  have h17 := bad 46 137 258 (by decide +kernel)
  have h18 := bad 47 136 258 (by decide +kernel)
  have h19 := bad 46 158 237 (by decide +kernel)
  have h20 := bad 46 157 238 (by decide +kernel)
  have h21 := bad 47 158 236 (by decide +kernel)
  have h22 := bad 47 156 238 (by decide +kernel)
  have h23 := bad 58 136 247 (by decide +kernel)
  have h24 := bad 58 137 246 (by decide +kernel)
  have h25 := bad 56 138 247 (by decide +kernel)
  have h26 := bad 56 137 248 (by decide +kernel)
  have h27 := bad 57 138 246 (by decide +kernel)
  have h28 := bad 56 148 237 (by decide +kernel)
  have h29 := bad 56 147 238 (by decide +kernel)
  have h30 := ex2 P exch 13 78 37 38 1 (by decide +kernel) (by decide +kernel)
  have h31 := ex2 P exch 13 156 135 136 0 (by decide +kernel) (by decide +kernel)
  have h32 := ex2 P exch 13 167 136 137 0 (by decide +kernel) (by decide +kernel)
  have h33 := ex2 P exch 13 178 137 138 0 (by decide +kernel) (by decide +kernel)
  have h34 := ex3 P exch 13 278 23 37 38 1 (by decide +kernel) (by decide +kernel)
  have h35 := ex2 P exch 13 348 34 38 1 (by decide +kernel) (by decide +kernel)
  have h36 := ex2 P exch 13 378 37 38 1 (by decide +kernel) (by decide +kernel)
  have h37 := ex3 P exch 13 578 35 37 38 1 (by decide +kernel) (by decide +kernel)
  have h38 := ex2 P exch 23 345 234 235 0 (by decide +kernel) (by decide +kernel)
  have h39 := ex3 P exch 34 567 45 46 47 3 (by decide +kernel) (by decide +kernel)
  have h40 := ex2 P exch 35 567 56 57 3 (by decide +kernel) (by decide +kernel)
  have h41 := ex2 P exch 36 45 46 56 3 (by decide +kernel) (by decide +kernel)
  have h42 := ex2 P exch 36 456 46 56 3 (by decide +kernel) (by decide +kernel)
  have h43 := ex2 P exch 36 468 46 68 3 (by decide +kernel) (by decide +kernel)
  have h44 := ex2 P exch 68 358 38 58 6 (by decide +kernel) (by decide +kernel)
  have h45 := ex2 P exch 68 578 58 78 6 (by decide +kernel) (by decide +kernel)
  have h46 := ex2 P exch 124 157 145 147 2 (by decide +kernel) (by decide +kernel)
  have h47 := ex2 P exch 125 567 256 257 1 (by decide +kernel) (by decide +kernel)
  have h48 := ex2 P exch 125 567 156 157 2 (by decide +kernel) (by decide +kernel)
  have h49 := ex2 P exch 137 36 37 367 1 (by decide +kernel) (by decide +kernel)
  have h50 := ex2 P exch 145 178 157 158 4 (by decide +kernel) (by decide +kernel)
  have h51 := ex2 P exch 145 178 147 148 5 (by decide +kernel) (by decide +kernel)
  have h52 := ex2 P exch 145 467 146 147 5 (by decide +kernel) (by decide +kernel)
  have h53 := ex2 P exch 147 468 146 148 7 (by decide +kernel) (by decide +kernel)
  have h54 := ex2 P exch 148 127 124 147 8 (by decide +kernel) (by decide +kernel)
  have h55 := ex2 P exch 157 258 125 158 7 (by decide +kernel) (by decide +kernel)
  have h56 := ex2 P exch 157 278 257 578 1 (by decide +kernel) (by decide +kernel)
  have h57 := ex2 P exch 157 568 156 158 7 (by decide +kernel) (by decide +kernel)
  have h58 := ex2 P exch 178 247 127 147 8 (by decide +kernel) (by decide +kernel)
  have h59 := ex2 P exch 178 347 137 147 8 (by decide +kernel) (by decide +kernel)
  have h60 := ex2 P exch 178 457 147 157 8 (by decide +kernel) (by decide +kernel)
  have h61 := ex2 P exch 178 458 148 158 7 (by decide +kernel) (by decide +kernel)
  have h62 := ex2 P exch 178 467 147 167 8 (by decide +kernel) (by decide +kernel)
  have h63 := ex3 P exch 235 467 234 236 237 5 (by decide +kernel) (by decide +kernel)
  have h64 := ex2 P exch 245 158 125 258 4 (by decide +kernel) (by decide +kernel)
  have h65 := ex3 P exch 245 178 145 457 458 2 (by decide +kernel) (by decide +kernel)
  have h66 := ex2 P exch 245 467 246 247 5 (by decide +kernel) (by decide +kernel)
  have h67 := ex2 P exch 245 468 246 248 5 (by decide +kernel) (by decide +kernel)
  have h68 := ex2 P exch 245 478 457 458 2 (by decide +kernel) (by decide +kernel)
  have h69 := ex2 P exch 245 478 247 248 5 (by decide +kernel) (by decide +kernel)
  have h70 := ex2 P exch 245 568 256 258 4 (by decide +kernel) (by decide +kernel)
  have h71 := ex2 P exch 245 578 457 458 2 (by decide +kernel) (by decide +kernel)
  have h72 := ex2 P exch 245 578 257 258 4 (by decide +kernel) (by decide +kernel)
  have h73 := ex2 P exch 257 178 157 578 2 (by decide +kernel) (by decide +kernel)
  have h74 := ex2 P exch 257 478 247 278 5 (by decide +kernel) (by decide +kernel)
  have h75 := ex2 P exch 258 478 248 278 5 (by decide +kernel) (by decide +kernel)
  have h76 := ex2 P exch 278 245 248 258 7 (by decide +kernel) (by decide +kernel)
  have h77 := ex2 P exch 278 245 247 257 8 (by decide +kernel) (by decide +kernel)
  have h78 := ex2 P exch 345 578 457 458 3 (by decide +kernel) (by decide +kernel)
  have h79 := ex2 P exch 345 578 357 358 4 (by decide +kernel) (by decide +kernel)
  have h80 := ex2 P exch 347 13 37 137 4 (by decide +kernel) (by decide +kernel)
  have h81 := ex2 P exch 348 578 358 378 4 (by decide +kernel) (by decide +kernel)
  have h82 := ex2 P exch 357 13 37 137 5 (by decide +kernel) (by decide +kernel)
  have h83 := ex2 P exch 358 178 138 378 5 (by decide +kernel) (by decide +kernel)
  have h84 := ex2 P exch 358 278 238 378 5 (by decide +kernel) (by decide +kernel)
  have h85 := ex2 P exch 358 478 348 378 5 (by decide +kernel) (by decide +kernel)
  have h86 := ex2 P exch 367 23 37 237 6 (by decide +kernel) (by decide +kernel)
  have h87 := ex2 P exch 457 178 157 578 4 (by decide +kernel) (by decide +kernel)
  have h88 := ex2 P exch 457 178 147 478 5 (by decide +kernel) (by decide +kernel)
  have h89 := ex3 P exch 458 13 58 158 358 4 (by decide +kernel) (by decide +kernel)
  have h90 := ex2 P exch 458 178 158 578 4 (by decide +kernel) (by decide +kernel)
  have h91 := ex2 P exch 458 178 148 478 5 (by decide +kernel) (by decide +kernel)
  have h92 := ex2 P exch 468 457 456 467 8 (by decide +kernel) (by decide +kernel)
  have h93 := ex3 P exch 478 13 48 148 348 7 (by decide +kernel) (by decide +kernel)
  have h94 := ex3 P exch 478 13 47 147 347 8 (by decide +kernel) (by decide +kernel)
  have h95 := ex3 P exch 478 23 47 247 347 8 (by decide +kernel) (by decide +kernel)
  have h96 := ex2 P exch 478 137 147 347 8 (by decide +kernel) (by decide +kernel)
  have h97 := ex2 P exch 478 234 247 347 8 (by decide +kernel) (by decide +kernel)
  have h98 := ex2 P exch 478 237 247 347 8 (by decide +kernel) (by decide +kernel)
  have h99 := ex2 P exch 478 245 248 458 7 (by decide +kernel) (by decide +kernel)
  have h100 := ex2 P exch 478 245 247 457 8 (by decide +kernel) (by decide +kernel)
  have h101 := ex2 P exch 568 135 158 358 6 (by decide +kernel) (by decide +kernel)
  have h102 := ex2 P exch 568 457 456 567 8 (by decide +kernel) (by decide +kernel)
  have h103 := ex2 P exch 578 245 258 458 7 (by decide +kernel) (by decide +kernel)
  have h104 := ex2 P exch 578 245 257 457 8 (by decide +kernel) (by decide +kernel)
  have h105 := ex3 P exch 678 245 278 478 578 6 (by decide +kernel) (by decide +kernel)
  have h106 := ex2 P exch 678 457 478 578 6 (by decide +kernel) (by decide +kernel)
  have h107 := ex2 P exch 678 457 467 567 8 (by decide +kernel) (by decide +kernel)
  have h108 := ex2 P exch 678 458 478 578 6 (by decide +kernel) (by decide +kernel)
  have h109 := ex2 P exch 678 458 468 568 7 (by decide +kernel) (by decide +kernel)
  have h114 : P (tr 23) → (¬ P (tr 234)) → (¬ P (tr 235)) → False := by
    intro p23 n234 n235
    have p345 : P (tr 345) := b345
    exact h38 p23 p345 n234 n235
  have h115 : P (tr 578) → (¬ P (tr 457)) → (¬ P (tr 458)) → False := by
    intro p578 n457 n458
    have p345 : P (tr 345) := b345
    exact h78 p345 p578 n457 n458
  have h116 : P (tr 578) → (¬ P (tr 357)) → (¬ P (tr 358)) → False := by
    intro p578 n357 n358
    have p345 : P (tr 345) := b345
    exact h79 p345 p578 n357 n358
  have h117 : P (tr 245) → (¬ P (tr 278)) → (¬ P (tr 478)) → (¬ P (tr 578)) → False := by
    intro p245 n278 n478 n578
    have p678 : P (tr 678) := b678
    exact h105 p678 p245 n278 n478 n578
  have h118 : P (tr 457) → (¬ P (tr 478)) → (¬ P (tr 578)) → False := by
    intro p457 n478 n578
    have p678 : P (tr 678) := b678
    exact h106 p678 p457 n478 n578
  have h119 : P (tr 457) → (¬ P (tr 467)) → (¬ P (tr 567)) → False := by
    intro p457 n467 n567
    have p678 : P (tr 678) := b678
    exact h107 p678 p457 n467 n567
  have h120 : P (tr 458) → (¬ P (tr 478)) → (¬ P (tr 578)) → False := by
    intro p458 n478 n578
    have p678 : P (tr 678) := b678
    exact h108 p678 p458 n478 n578
  have h121 : P (tr 458) → (¬ P (tr 468)) → (¬ P (tr 568)) → False := by
    intro p458 n468 n568
    have p678 : P (tr 678) := b678
    exact h109 p678 p458 n468 n568
  have h122 : P (tr 258) → P (tr 347) → P (tr 358) → P (tr 457) → P (tr 468) → False := by
    intro p258 p347 p358 p457 p468
    have p178 : P (tr 178) := b178
    have p245 : P (tr 245) := b245
    have p36 : P (tr 36) := b36
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have p137 : P (tr 137) := Classical.byContradiction fun u => h59 p178 p347 u n147
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have n46 : ¬ P (tr 46) := fun u => h17 u p137 p258
    have p246 : P (tr 246) := Classical.byContradiction fun u => h67 p245 p468 u n248
    have p68 : P (tr 68) := Classical.byContradiction fun u => h43 p36 p468 n46 u
    have n38 : ¬ P (tr 38) := fun u => h10 u p157 p246
    have n58 : ¬ P (tr 58) := fun u => h24 u p137 p246
    exact h44 p68 p358 n38 n58
  have h123 : P (tr 248) → P (tr 125) → P (tr 256) → P (tr 378) → P (tr 457) → P (tr 567) → False := by
    intro p248 p125 p256 p378 p457 p567
    have p36 : P (tr 36) := b36
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    have p147 : P (tr 147) := Classical.byContradiction fun u => h60 p178 p457 u n157
    have n38 : ¬ P (tr 38) := fun u => h4 u p147 p256
    have p37 : P (tr 37) := Classical.byContradiction fun u => h36 p13 p378 u n38
    have p156 : P (tr 156) := Classical.byContradiction fun u => h48 p125 p567 u n157
    exact h14 p37 p156 p248
  have h124 : (¬ P (tr 258)) → P (tr 378) → P (tr 457) → P (tr 458) → P (tr 478) → P (tr 567) → P (tr 568) → P (tr 578) → False := by
    intro n258 p378 p457 p458 p478 p567 p568 p578
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p257 : P (tr 257) := Classical.byContradiction fun u => h72 p245 p578 u n258
    have p256 : P (tr 256) := Classical.byContradiction fun u => h70 p245 p568 u n258
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    have p158 : P (tr 158) := Classical.byContradiction fun u => h61 p178 p458 n148 u
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have p125 : P (tr 125) := Classical.byContradiction fun u => h64 p245 p158 u n258
    have n248 : ¬ P (tr 248) := fun u => h123 u p125 p256 p378 p457 p567
    exact h69 p245 p478 n247 n248
  have h125 : (¬ P (tr 347)) → P (tr 167) → P (tr 258) → P (tr 478) → False := by
    intro n347 p167 p258 p478
    have p36 : P (tr 36) := b36
    have p13 : P (tr 13) := b13
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have n137 : ¬ P (tr 137) := fun u => h96 p478 u n147 n347
    have p47 : P (tr 47) := Classical.byContradiction fun u => h94 p478 p13 u n147 n347
    have p136 : P (tr 136) := Classical.byContradiction fun u => h32 p13 p167 u n137
    exact h18 p47 p136 p258
  have h126 : P (tr 258) → P (tr 457) → P (tr 458) → P (tr 467) → P (tr 468) → P (tr 478) → False := by
    intro p258 p457 p458 p467 p468 p478
    have p178 : P (tr 178) := b178
    have p245 : P (tr 245) := b245
    have p36 : P (tr 36) := b36
    have p13 : P (tr 13) := b13
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have p167 : P (tr 167) := Classical.byContradiction fun u => h62 p178 p467 n147 u
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p347 : P (tr 347) := Classical.byContradiction fun u => h125 u p167 p258 p478
    have p137 : P (tr 137) := Classical.byContradiction fun u => h59 p178 p347 u n147
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have p246 : P (tr 246) := Classical.byContradiction fun u => h67 p245 p468 u n248
    have n358 : ¬ P (tr 358) := fun u => h122 p258 p347 u p457 p468
    have n158 : ¬ P (tr 158) := fun u => h11 p36 u p247
    have n58 : ¬ P (tr 58) := fun u => h24 u p137 p246
    exact h89 p458 p13 n58 n158 n358
  have h127 : (¬ P (tr 358)) → (¬ P (tr 37)) → (¬ P (tr 148)) → (¬ P (tr 378)) → P (tr 256) → P (tr 478) → P (tr 578) → False := by
    intro n358 n37 n148 n378 p256 p478 p578
    have p13 : P (tr 13) := b13
    have p357 : P (tr 357) := Classical.byContradiction fun u => h116 p578 u n358
    have n348 : ¬ P (tr 348) := fun u => h81 u p578 n358 n378
    have p137 : P (tr 137) := Classical.byContradiction fun u => h82 p357 p13 n37 u
    have p48 : P (tr 48) := Classical.byContradiction fun u => h93 p478 p13 u n148 n348
    exact h15 p48 p137 p256
  have h130 : (¬ P (tr 458)) → P (tr 478) → P (tr 578) → False := by
    intro n458 p478 p578
    have p245 : P (tr 245) := b245
    have p36 : P (tr 36) := b36
    have p178 : P (tr 178) := b178
    have p258 : P (tr 258) := Classical.byContradiction fun u => h103 p578 p245 u n458
    have p457 : P (tr 457) := Classical.byContradiction fun u => h71 p245 p578 u n458
    have p248 : P (tr 248) := Classical.byContradiction fun u => h99 p478 p245 u n458
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    exact h60 p178 p457 n147 n157
  have h134 : (¬ P (tr 457)) → P (tr 478) → P (tr 578) → False := by
    intro n457 p478 p578
    have p245 : P (tr 245) := b245
    have p36 : P (tr 36) := b36
    have p178 : P (tr 178) := b178
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p247 : P (tr 247) := Classical.byContradiction fun u => h100 p478 p245 u n457
    have p257 : P (tr 257) := Classical.byContradiction fun u => h104 p578 p245 u n457
    have n158 : ¬ P (tr 158) := fun u => h11 p36 u p247
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    exact h61 p178 p458 n148 n158
  have h135 : P (tr 358) → (¬ P (tr 378)) → P (tr 278) → P (tr 156) → P (tr 157) → P (tr 478) → P (tr 567) → False := by
    intro p358 n378 p278 p156 p157 p478 p567
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have p36 : P (tr 36) := b36
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have n38 : ¬ P (tr 38) := fun u => h9 u p156 p247
    have p138 : P (tr 138) := Classical.byContradiction fun u => h83 p358 p178 u n378
    have p348 : P (tr 348) := Classical.byContradiction fun u => h85 p358 p478 u n378
    have p238 : P (tr 238) := Classical.byContradiction fun u => h84 p358 p278 u n378
    have n56 : ¬ P (tr 56) := fun u => h25 u p138 p247
    have p34 : P (tr 34) := Classical.byContradiction fun u => h35 p13 p348 u n38
    have n46 : ¬ P (tr 46) := fun u => h20 u p157 p238
    have n47 : ¬ P (tr 47) := fun u => h22 u p156 p238
    have n45 : ¬ P (tr 45) := fun u => h41 p36 u n46 n56
    exact h39 p34 p567 n45 n46 n47
  have h136 : (¬ P (tr 158)) → P (tr 478) → P (tr 567) → P (tr 568) → P (tr 578) → False := by
    intro n158 p478 p567 p568 p578
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p13 : P (tr 13) := b13
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p148 : P (tr 148) := Classical.byContradiction fun u => h61 p178 p458 u n158
    have n257 : ¬ P (tr 257) := fun u => h5 p36 p148 u
    have p258 : P (tr 258) := Classical.byContradiction fun u => h72 p245 p578 n257 u
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p156 : P (tr 156) := Classical.byContradiction fun u => h57 p157 p568 u n158
    have p125 : P (tr 125) := Classical.byContradiction fun u => h55 p157 p258 u n158
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have p278 : P (tr 278) := Classical.byContradiction fun u => h75 p258 p478 n248 u
    have n38 : ¬ P (tr 38) := fun u => h9 u p156 p247
    have p256 : P (tr 256) := Classical.byContradiction fun u => h47 p125 p567 u n257
    have n37 : ¬ P (tr 37) := fun u => h7 u p148 p256
    have n378 : ¬ P (tr 378) := fun u => h36 p13 u n37 n38
    have n358 : ¬ P (tr 358) := fun u => h135 u n378 p278 p156 p157 p478 p567
    have n135 : ¬ P (tr 135) := fun u => h101 p568 u n158 n358
    have p58 : P (tr 58) := Classical.byContradiction fun u => h89 p458 p13 u n158 n358
    have p136 : P (tr 136) := Classical.byContradiction fun u => h31 p13 p156 n135 u
    exact h23 p58 p136 p247
  have h137 : P (tr 478) → P (tr 567) → P (tr 568) → P (tr 578) → False := by
    intro p478 p567 p568 p578
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have p36 : P (tr 36) := b36
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have p158 : P (tr 158) := Classical.byContradiction fun u => h136 u p478 p567 p568 p578
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have p248 : P (tr 248) := Classical.byContradiction fun u => h69 p245 p478 n247 u
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    have p147 : P (tr 147) := Classical.byContradiction fun u => h60 p178 p457 u n157
    have n258 : ¬ P (tr 258) := fun u => h6 p36 p147 u
    have p257 : P (tr 257) := Classical.byContradiction fun u => h72 p245 p578 u n258
    have p256 : P (tr 256) := Classical.byContradiction fun u => h70 p245 p568 u n258
    have n378 : ¬ P (tr 378) := fun u => h124 n258 u p457 p458 p478 p567 p568 p578
    have p125 : P (tr 125) := Classical.byContradiction fun u => h64 p245 p158 u n258
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    have p278 : P (tr 278) := Classical.byContradiction fun u => h74 p257 p478 n247 u
    have n38 : ¬ P (tr 38) := fun u => h4 u p147 p256
    have p156 : P (tr 156) := Classical.byContradiction fun u => h48 p125 p567 u n157
    have n37 : ¬ P (tr 37) := fun u => h14 u p156 p248
    have p358 : P (tr 358) := Classical.byContradiction fun u => h127 u n37 n148 n378 p256 p478 p578
    have p138 : P (tr 138) := Classical.byContradiction fun u => h83 p358 p178 u n378
    have p348 : P (tr 348) := Classical.byContradiction fun u => h85 p358 p478 u n378
    have p238 : P (tr 238) := Classical.byContradiction fun u => h84 p358 p278 u n378
    have n46 : ¬ P (tr 46) := fun u => h16 u p138 p257
    have p34 : P (tr 34) := Classical.byContradiction fun u => h35 p13 p348 u n38
    have n47 : ¬ P (tr 47) := fun u => h22 u p156 p238
    have n56 : ¬ P (tr 56) := fun u => h29 u p147 p238
    have p45 : P (tr 45) := Classical.byContradiction fun u => h39 p34 p567 u n46 n47
    exact h41 p36 p45 n46 n56
  have h138 : (¬ P (tr 258)) → (¬ P (tr 478)) → P (tr 578) → False := by
    intro n258 n478 p578
    have p245 : P (tr 245) := b245
    have p36 : P (tr 36) := b36
    have p178 : P (tr 178) := b178
    have p257 : P (tr 257) := Classical.byContradiction fun u => h72 p245 p578 u n258
    have p458 : P (tr 458) := Classical.byContradiction fun u => h103 p578 p245 n258 u
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    exact h91 p458 p178 n148 n478
  have h139 : (¬ P (tr 478)) → P (tr 578) → False := by
    intro n478 p578
    have p36 : P (tr 36) := b36
    have p178 : P (tr 178) := b178
    have p245 : P (tr 245) := b245
    have p258 : P (tr 258) := Classical.byContradiction fun u => h138 u n478 p578
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have n457 : ¬ P (tr 457) := fun u => h88 u p178 n147 n478
    have p458 : P (tr 458) := Classical.byContradiction fun u => h115 p578 n457 u
    have p257 : P (tr 257) := Classical.byContradiction fun u => h104 p578 p245 u n457
    have p148 : P (tr 148) := Classical.byContradiction fun u => h91 p458 p178 u n478
    exact h5 p36 p148 p257
  have h140 : P (tr 258) → P (tr 568) → P (tr 578) → False := by
    intro p258 p568 p578
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have p36 : P (tr 36) := b36
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have n567 : ¬ P (tr 567) := fun u => h137 p478 u p568 p578
    have p467 : P (tr 467) := Classical.byContradiction fun u => h119 p457 u n567
    have p456 : P (tr 456) := Classical.byContradiction fun u => h102 p568 p457 u n567
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have p167 : P (tr 167) := Classical.byContradiction fun u => h62 p178 p467 n147 u
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p347 : P (tr 347) := Classical.byContradiction fun u => h125 u p167 p258 p478
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have p278 : P (tr 278) := Classical.byContradiction fun u => h75 p258 p478 n248 u
    have p137 : P (tr 137) := Classical.byContradiction fun u => h59 p178 p347 u n147
    have n158 : ¬ P (tr 158) := fun u => h11 p36 u p247
    have p127 : P (tr 127) := Classical.byContradiction fun u => h58 p178 p247 u n147
    have n46 : ¬ P (tr 46) := fun u => h17 u p137 p258
    have p148 : P (tr 148) := Classical.byContradiction fun u => h61 p178 p458 u n158
    have p156 : P (tr 156) := Classical.byContradiction fun u => h57 p157 p568 u n158
    have p124 : P (tr 124) := Classical.byContradiction fun u => h54 p148 p127 u n147
    have p56 : P (tr 56) := Classical.byContradiction fun u => h42 p36 p456 n46 u
    have n38 : ¬ P (tr 38) := fun u => h9 u p156 p247
    have p145 : P (tr 145) := Classical.byContradiction fun u => h46 p124 p157 u n147
    have n237 : ¬ P (tr 237) := fun u => h28 p56 p148 u
    have p146 : P (tr 146) := Classical.byContradiction fun u => h52 p145 p467 u n147
    have n37 : ¬ P (tr 37) := fun u => h8 u p146 p258
    have p23 : P (tr 23) := Classical.byContradiction fun u => h34 p13 p278 u n37 n38
    have p367 : P (tr 367) := Classical.byContradiction fun u => h49 p137 p36 n37 u
    exact h86 p367 p23 n37 n237
  have h141 : P (tr 568) → P (tr 578) → False := by
    intro p568 p578
    have p245 : P (tr 245) := b245
    have p13 : P (tr 13) := b13
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have n567 : ¬ P (tr 567) := fun u => h137 p478 u p568 p578
    have p456 : P (tr 456) := Classical.byContradiction fun u => h102 p568 p457 u n567
    have p467 : P (tr 467) := Classical.byContradiction fun u => h119 p457 u n567
    have n258 : ¬ P (tr 258) := fun u => h140 u p568 p578
    have p257 : P (tr 257) := Classical.byContradiction fun u => h72 p245 p578 u n258
    have p256 : P (tr 256) := Classical.byContradiction fun u => h70 p245 p568 u n258
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    have p158 : P (tr 158) := Classical.byContradiction fun u => h61 p178 p458 n148 u
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have p248 : P (tr 248) := Classical.byContradiction fun u => h69 p245 p478 n247 u
    have p278 : P (tr 278) := Classical.byContradiction fun u => h74 p257 p478 n247 u
    have p246 : P (tr 246) := Classical.byContradiction fun u => h66 p245 p467 u n247
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    have n37 : ¬ P (tr 37) := fun u => h13 u p158 p246
    have p147 : P (tr 147) := Classical.byContradiction fun u => h60 p178 p457 u n157
    have n38 : ¬ P (tr 38) := fun u => h4 u p147 p256
    have n378 : ¬ P (tr 378) := fun u => h36 p13 u n37 n38
    have p358 : P (tr 358) := Classical.byContradiction fun u => h127 u n37 n148 n378 p256 p478 p578
    have p138 : P (tr 138) := Classical.byContradiction fun u => h83 p358 p178 u n378
    have p238 : P (tr 238) := Classical.byContradiction fun u => h84 p358 p278 u n378
    have n46 : ¬ P (tr 46) := fun u => h16 u p138 p257
    have n56 : ¬ P (tr 56) := fun u => h29 u p147 p238
    exact h42 p36 p456 n46 n56
  have h142 : (¬ P (tr 46)) → (¬ P (tr 56)) → (¬ P (tr 78)) → P (tr 23) → (¬ P (tr 37)) → P (tr 158) → P (tr 578) → False := by
    intro n46 n56 n78 p23 n37 p158 p578
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p13 : P (tr 13) := b13
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have n568 : ¬ P (tr 568) := fun u => h141 u p578
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p468 : P (tr 468) := Classical.byContradiction fun u => h121 p458 u n568
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have n456 : ¬ P (tr 456) := fun u => h42 p36 u n46 n56
    have p68 : P (tr 68) := Classical.byContradiction fun u => h43 p36 p468 n46 u
    have p467 : P (tr 467) := Classical.byContradiction fun u => h92 p468 p457 n456 u
    have p58 : P (tr 58) := Classical.byContradiction fun u => h45 p68 p578 u n78
    have p246 : P (tr 246) := Classical.byContradiction fun u => h66 p245 p467 u n247
    have n137 : ¬ P (tr 137) := fun u => h24 p58 u p246
    have n347 : ¬ P (tr 347) := fun u => h80 u p13 n37 n137
    have n234 : ¬ P (tr 234) := fun u => h97 p478 u n247 n347
    have n237 : ¬ P (tr 237) := fun u => h98 p478 u n247 n347
    have p47 : P (tr 47) := Classical.byContradiction fun u => h95 p478 p23 u n247 n347
    have p235 : P (tr 235) := Classical.byContradiction fun u => h114 p23 n234 u
    have n236 : ¬ P (tr 236) := fun u => h21 p47 p158 u
    exact h63 p235 p467 n234 n236 n237
  have h143 : P (tr 46) → P (tr 23) → (¬ P (tr 37)) → P (tr 158) → P (tr 257) → False := by
    intro p46 p23 n37 p158 p257
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have p36 : P (tr 36) := b36
    have n237 : ¬ P (tr 237) := fun u => h19 p46 p158 u
    have n138 : ¬ P (tr 138) := fun u => h16 p46 u p257
    have n367 : ¬ P (tr 367) := fun u => h86 u p23 n37 n237
    have p137 : P (tr 137) := Classical.byContradiction fun u => h33 p13 p178 u n138
    exact h49 p137 p36 n37 n367
  have h144 : (¬ P (tr 37)) → P (tr 257) → P (tr 578) → False := by
    intro n37 p257 p578
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p13 : P (tr 13) := b13
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    have n568 : ¬ P (tr 568) := fun u => h141 u p578
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p468 : P (tr 468) := Classical.byContradiction fun u => h121 p458 u n568
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have p158 : P (tr 158) := Classical.byContradiction fun u => h61 p178 p458 n148 u
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have p248 : P (tr 248) := Classical.byContradiction fun u => h69 p245 p478 n247 u
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    have p147 : P (tr 147) := Classical.byContradiction fun u => h60 p178 p457 u n157
    have p146 : P (tr 146) := Classical.byContradiction fun u => h53 p147 p468 u n148
    have n38 : ¬ P (tr 38) := fun u => h3 u p146 p257
    have p278 : P (tr 278) := Classical.byContradiction fun u => h74 p257 p478 n247 u
    have n378 : ¬ P (tr 378) := fun u => h36 p13 u n37 n38
    have p23 : P (tr 23) := Classical.byContradiction fun u => h34 p13 p278 u n37 n38
    have n78 : ¬ P (tr 78) := fun u => h30 p13 u n37 n38
    have n46 : ¬ P (tr 46) := fun u => h143 u p23 n37 p158 p257
    have p56 : P (tr 56) := Classical.byContradiction fun u => h142 n46 u n78 p23 n37 p158 p578
    have n137 : ¬ P (tr 137) := fun u => h26 p56 u p248
    have n238 : ¬ P (tr 238) := fun u => h29 p56 p147 u
    have n357 : ¬ P (tr 357) := fun u => h82 u p13 n37 n137
    have n358 : ¬ P (tr 358) := fun u => h84 u p278 n238 n378
    exact h116 p578 n357 n358
  have h145 : (¬ P (tr 258)) → P (tr 578) → False := by
    intro n258 p578
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p257 : P (tr 257) := Classical.byContradiction fun u => h72 p245 p578 u n258
    have n148 : ¬ P (tr 148) := fun u => h5 p36 u p257
    have p158 : P (tr 158) := Classical.byContradiction fun u => h61 p178 p458 n148 u
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    have p125 : P (tr 125) := Classical.byContradiction fun u => h64 p245 p158 u n258
    have p248 : P (tr 248) := Classical.byContradiction fun u => h69 p245 p478 n247 u
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    have p37 : P (tr 37) := Classical.byContradiction fun u => h144 u p257 p578
    have n156 : ¬ P (tr 156) := fun u => h14 p37 u p248
    have n246 : ¬ P (tr 246) := fun u => h13 p37 p158 u
    have n567 : ¬ P (tr 567) := fun u => h48 p125 u n156 n157
    have n467 : ¬ P (tr 467) := fun u => h66 p245 u n246 n247
    exact h119 p457 n467 n567
  have h146 : P (tr 56) → P (tr 578) → False := by
    intro p56 p578
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have p13 : P (tr 13) := b13
    have p36 : P (tr 36) := b36
    have p258 : P (tr 258) := Classical.byContradiction fun u => h145 u p578
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p278 : P (tr 278) := Classical.byContradiction fun u => h75 p258 p478 n248 u
    have n568 : ¬ P (tr 568) := fun u => h141 u p578
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p468 : P (tr 468) := Classical.byContradiction fun u => h121 p458 u n568
    have p246 : P (tr 246) := Classical.byContradiction fun u => h67 p245 p468 u n248
    have n38 : ¬ P (tr 38) := fun u => h10 u p157 p246
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have n158 : ¬ P (tr 158) := fun u => h11 p36 u p247
    have p148 : P (tr 148) := Classical.byContradiction fun u => h61 p178 p458 u n158
    have n467 : ¬ P (tr 467) := fun u => h126 p258 p457 p458 u p468 p478
    have p567 : P (tr 567) := Classical.byContradiction fun u => h119 p457 n467 u
    have n257 : ¬ P (tr 257) := fun u => h5 p36 p148 u
    have p125 : P (tr 125) := Classical.byContradiction fun u => h55 p157 p258 u n158
    have p256 : P (tr 256) := Classical.byContradiction fun u => h47 p125 p567 u n257
    have n37 : ¬ P (tr 37) := fun u => h7 u p148 p256
    have p23 : P (tr 23) := Classical.byContradiction fun u => h34 p13 p278 u n37 n38
    have n237 : ¬ P (tr 237) := fun u => h28 p56 p148 u
    have n138 : ¬ P (tr 138) := fun u => h25 p56 u p247
    have n367 : ¬ P (tr 367) := fun u => h86 u p23 n37 n237
    have p137 : P (tr 137) := Classical.byContradiction fun u => h33 p13 p178 u n138
    exact h49 p137 p36 n37 n367
  have h147 : P (tr 478) → P (tr 578) → False := by
    intro p478 p578
    have p13 : P (tr 13) := b13
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p458 : P (tr 458) := Classical.byContradiction fun u => h130 u p478 p578
    have p457 : P (tr 457) := Classical.byContradiction fun u => h134 u p478 p578
    have n568 : ¬ P (tr 568) := fun u => h141 u p578
    have p468 : P (tr 468) := Classical.byContradiction fun u => h121 p458 u n568
    have p258 : P (tr 258) := Classical.byContradiction fun u => h145 u p578
    have n147 : ¬ P (tr 147) := fun u => h6 p36 u p258
    have n467 : ¬ P (tr 467) := fun u => h126 p258 p457 p458 u p468 p478
    have p157 : P (tr 157) := Classical.byContradiction fun u => h60 p178 p457 n147 u
    have p567 : P (tr 567) := Classical.byContradiction fun u => h119 p457 n467 u
    have p456 : P (tr 456) := Classical.byContradiction fun u => h92 p468 p457 u n467
    have n248 : ¬ P (tr 248) := fun u => h12 p36 p157 u
    have p247 : P (tr 247) := Classical.byContradiction fun u => h69 p245 p478 u n248
    have p246 : P (tr 246) := Classical.byContradiction fun u => h67 p245 p468 u n248
    have n158 : ¬ P (tr 158) := fun u => h11 p36 u p247
    have n38 : ¬ P (tr 38) := fun u => h10 u p157 p246
    have p148 : P (tr 148) := Classical.byContradiction fun u => h61 p178 p458 u n158
    have p125 : P (tr 125) := Classical.byContradiction fun u => h55 p157 p258 u n158
    have n257 : ¬ P (tr 257) := fun u => h5 p36 p148 u
    have p256 : P (tr 256) := Classical.byContradiction fun u => h47 p125 p567 u n257
    have n37 : ¬ P (tr 37) := fun u => h7 u p148 p256
    have p35 : P (tr 35) := Classical.byContradiction fun u => h37 p13 p578 u n37 n38
    have n56 : ¬ P (tr 56) := fun u => h146 u p578
    have p46 : P (tr 46) := Classical.byContradiction fun u => h42 p36 p456 u n56
    have p57 : P (tr 57) := Classical.byContradiction fun u => h40 p35 p567 n56 u
    have n137 : ¬ P (tr 137) := fun u => h17 p46 u p258
    have n138 : ¬ P (tr 138) := fun u => h27 p57 u p246
    exact h33 p13 p178 n137 n138
  have h148 : P (tr 578) → False := by
    intro p578
    have p478 : P (tr 478) := Classical.byContradiction fun u => h139 u p578
    exact h147 p478 p578
  have h149 : (¬ P (tr 478)) → (¬ P (tr 158)) → (¬ P (tr 257)) → False := by
    intro n478 n158 n257
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have n458 : ¬ P (tr 458) := fun u => h90 u p178 n158 n578
    have p278 : P (tr 278) := Classical.byContradiction fun u => h117 p245 u n478 n578
    have n457 : ¬ P (tr 457) := fun u => h118 u n478 n578
    have n157 : ¬ P (tr 157) := fun u => h56 u p278 n257 n578
    have p145 : P (tr 145) := Classical.byContradiction fun u => h65 p245 p178 u n457 n458
    exact h50 p145 p178 n157 n158
  have h150 : P (tr 478) → (¬ P (tr 458)) → False := by
    intro p478 n458
    have p178 : P (tr 178) := b178
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p248 : P (tr 248) := Classical.byContradiction fun u => h99 p478 p245 u n458
    have p457 : P (tr 457) := Classical.byContradiction fun u => h68 p245 p478 u n458
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    exact h87 p457 p178 n157 n578
  have h151 : (¬ P (tr 158)) → (¬ P (tr 257)) → False := by
    intro n158 n257
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have p178 : P (tr 178) := b178
    have n458 : ¬ P (tr 458) := fun u => h90 u p178 n158 n578
    have p478 : P (tr 478) := Classical.byContradiction fun u => h149 u n158 n257
    exact h150 p478 n458
  have h152 : P (tr 478) → (¬ P (tr 247)) → False := by
    intro p478 n247
    have p178 : P (tr 178) := b178
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have p36 : P (tr 36) := b36
    have p245 : P (tr 245) := b245
    have p248 : P (tr 248) := Classical.byContradiction fun u => h69 p245 p478 n247 u
    have p457 : P (tr 457) := Classical.byContradiction fun u => h100 p478 p245 n247 u
    have n157 : ¬ P (tr 157) := fun u => h12 p36 u p248
    exact h87 p457 p178 n157 n578
  have h153 : (¬ P (tr 247)) → (¬ P (tr 257)) → False := by
    intro n247 n257
    have p245 : P (tr 245) := b245
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have n278 : ¬ P (tr 278) := fun u => h77 u p245 n247 n257
    have p478 : P (tr 478) := Classical.byContradiction fun u => h117 p245 n278 u n578
    exact h152 p478 n247
  have h154 : (¬ P (tr 257)) → False := by
    intro n257
    have p36 : P (tr 36) := b36
    have p158 : P (tr 158) := Classical.byContradiction fun u => h151 u n257
    have n247 : ¬ P (tr 247) := fun u => h11 p36 p158 u
    exact h153 n247 n257
  have h155 : (¬ P (tr 157)) → False := by
    intro n157
    have p257 : P (tr 257) := Classical.byContradiction fun u => h154 u
    have p178 : P (tr 178) := b178
    have n578 : ¬ P (tr 578) := fun u => h148 u
    exact h73 p257 p178 n157 n578
  have h156 : P (tr 148) → False := by
    intro p148
    have p257 : P (tr 257) := Classical.byContradiction fun u => h154 u
    have p36 : P (tr 36) := b36
    exact h5 p36 p148 p257
  have h157 : P (tr 248) → False := by
    intro p248
    have p157 : P (tr 157) := Classical.byContradiction fun u => h155 u
    have p36 : P (tr 36) := b36
    exact h12 p36 p157 p248
  have h158 : P (tr 478) → False := by
    intro p478
    have n578 : ¬ P (tr 578) := fun u => h148 u
    have p178 : P (tr 178) := b178
    have p36 : P (tr 36) := b36
    have p458 : P (tr 458) := Classical.byContradiction fun u => h150 p478 u
    have p247 : P (tr 247) := Classical.byContradiction fun u => h152 p478 u
    have p158 : P (tr 158) := Classical.byContradiction fun u => h90 p458 p178 u n578
    exact h11 p36 p158 p247
  have h159 : P (tr 458) → False := by
    intro p458
    have n478 : ¬ P (tr 478) := fun u => h158 u
    have n578 : ¬ P (tr 578) := fun u => h148 u
    exact h120 p458 n478 n578
  have h160 : (¬ P (tr 278)) → False := by
    intro n278
    have n478 : ¬ P (tr 478) := fun u => h158 u
    have p245 : P (tr 245) := b245
    have n578 : ¬ P (tr 578) := fun u => h148 u
    exact h117 p245 n278 n478 n578
  have h161 : P (tr 457) → False := by
    intro p457
    have n478 : ¬ P (tr 478) := fun u => h158 u
    have n578 : ¬ P (tr 578) := fun u => h148 u
    exact h118 p457 n478 n578
  have h162 : (¬ P (tr 258)) → False := by
    intro n258
    have p278 : P (tr 278) := Classical.byContradiction fun u => h160 u
    have p245 : P (tr 245) := b245
    have n248 : ¬ P (tr 248) := fun u => h157 u
    exact h76 p278 p245 n248 n258
  have h163 : (¬ P (tr 145)) → False := by
    intro n145
    have n457 : ¬ P (tr 457) := fun u => h161 u
    have p245 : P (tr 245) := b245
    have p178 : P (tr 178) := b178
    have n458 : ¬ P (tr 458) := fun u => h159 u
    exact h65 p245 p178 n145 n457 n458
  have h164 : P (tr 147) → False := by
    intro p147
    have p258 : P (tr 258) := Classical.byContradiction fun u => h162 u
    have p36 : P (tr 36) := b36
    exact h6 p36 p147 p258
  have p145 : P (tr 145) := Classical.byContradiction fun u => h163 u
  have n147 : ¬ P (tr 147) := fun u => h164 u
  have p178 : P (tr 178) := b178
  have n148 : ¬ P (tr 148) := fun u => h156 u
  exact h51 p145 p178 n147 n148

end RankThree


namespace RankThree
open Set Matroid

lemma swapPair {α : Type*} {M : Matroid α} {A B : Set α} (ha : M.IsBase A)
    (hb : M.IsBase B) {x : α} (hx : x ∈ A) :
    ∃ y ∈ B, M.IsBase (insert y (A \ {x})) ∧ M.IsBase (insert x (B \ {y})) := by
  let J := {S : Set α | S ⊆ B ∧ x ∈ M.closure S}
  have hj : B ∈ J := ⟨le_rfl,by rw [hb.closure_eq]; exact ha.subset_ground hx⟩
  have hc : x ∈ M.closure (⋂₀ J) := by
    rw [hb.indep.closure_sInter_eq_biInter_closure_of_forall_subset
      (show J.Nonempty from ⟨_,hj⟩) (fun S h => h.1)]
    exact mem_iInter₂.mpr fun S h => h.2
  have ex : ¬ (⋂₀ J) ⊆ M.closure (A \ {x}) := by
    intro hs
    have hh : x ∈ M.closure (A \ {x}) :=
      Matroid.closure_subset_closure_of_subset_closure hs hc
    have h' : x ∈ M.closure (A \ {x}) ∩ A := ⟨hh,hx⟩
    rw [ha.indep.closure_inter_eq_self_of_subset sdiff_subset] at h'
    exact h'.2 rfl
  obtain ⟨y,hy,hout⟩ := Set.not_subset.mp ex
  have hyB := sInter_subset_of_mem hj hy
  refine ⟨y,hyB,ha.exchange_base_of_notMem_closure hx hout (hb.subset_ground hyB),
    hb.exchange_base_of_notMem_closure hyB ?_ (ha.subset_ground hx)⟩
  intro h
  have hJ : B \ {y} ∈ J := ⟨sdiff_subset,h⟩
  exact (sInter_subset_of_mem hJ hy).2 rfl

end RankThree


namespace RankThree
open Set Matroid

def basisOn {α : Type*} (M : Matroid α) (v : Label → α) (A : Finset Label) :=
  M.IsBase (v '' (A : Set Label)) ∧ A.card = 3

lemma exchange_image {α : Type*} (M : Matroid α) (hr : M.eRank = 3) (v : Label → α) :
    Exchange (basisOn M v) := by
  intro a b ha hb x hx
  obtain ⟨hxa,hxb⟩ := Finset.mem_sdiff.mp hx
  have inj : Set.InjOn v (↑a : Set Label) := by
    refine (Finset.finite_toSet a).injOn_of_encard_image_eq ?_
    simp [ha.1.encard_eq_eRank,hr,ha.2]
  have hremove : v '' (↑(a.erase x) : Set Label) = v '' (↑a : Set Label) \ {v x} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨hne,h⟩ := Finset.mem_erase.mp hy
      exact ⟨mem_image_of_mem v h,fun hh => hne (inj h hxa hh)⟩
    rintro ⟨⟨y,hy,rfl⟩,hne⟩
    exact ⟨y,Finset.mem_erase.mpr ⟨fun h => hne (congrArg v h),hy⟩,rfl⟩
  have insertBase (y : Label) (hy : y ∉ a)
      (h : M.IsBase (insert (v y) (v '' (↑a : Set Label) \ {v x}))) :
      basisOn M v (insert y (a.erase x)) := by
    refine ⟨?_,?_⟩
    · rw [Finset.coe_insert,image_insert_eq,hremove]
      exact h
    · rw [Finset.card_insert_of_notMem (by simp [hy]),Finset.card_erase_of_mem hxa,ha.2]
  by_cases he : v x ∈ v '' (b : Set Label)
  · obtain ⟨y,hy,hyx⟩ := he
    have hna : y ∉ a := fun h => hxb ((inj h hxa hyx) ▸ hy)
    refine ⟨y,Finset.mem_sdiff.mpr ⟨hy,hna⟩,insertBase y hna ?_⟩
    rw [hyx,insert_sdiff_singleton,insert_eq_of_mem (mem_image_of_mem v hxa)]
    exact ha.1
  obtain ⟨_,⟨⟨y,hy,rfl⟩,hne⟩,h⟩ := ha.1.exchange hb.1
    (show v x ∈ v '' (↑a : Set Label) \ v '' (↑b : Set Label)
      from ⟨mem_image_of_mem v hxa,he⟩)
  have hna : y ∉ a := fun h => hne (mem_image_of_mem v h)
  exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,hna⟩,insertBase y hna h⟩

lemma splitPair {α : Type*} {B : Set α} (hb : B.encard=3) {b : α} (h : b ∈ B) :
    ∃ u v, B \ {b} = {u,v} ∧ B = {b,u,v} := by
  have h2 : (B \ {b}).encard=2 := by rw [encard_sdiff_singleton_of_mem h,hb]; rfl
  obtain ⟨u,v,_,he⟩ := encard_eq_two.mp h2
  exact ⟨u,v,he,by rw [← he,insert_sdiff_singleton,insert_eq_of_mem h]⟩

lemma normalized {α : Type*} (M : Matroid α) (B : Fin 3 → Set α)
    (hc : ∀ i, (B i).encard=3) (hB : ∀ i, M.IsBase (B i)) :
    ∃ v : Label → α, (∀ i, v '' (row i : Set Label) = B i) ∧
      M.IsBase (v '' (tr 13 : Set Label)) ∧ M.IsBase (v '' (tr 245 : Set Label)) ∧
      M.IsBase (v '' (tr 36 : Set Label)) ∧ M.IsBase (v '' (tr 178 : Set Label)) := by
  obtain ⟨a,b,c,hab,hac,hbc,h0⟩ := encard_eq_three.mp (hc 0)
  obtain ⟨d,hd1,hA,hD⟩ := swapPair (hB 0) (hB 1) (show c ∈ B 0 by simp [h0])
  obtain ⟨e,f,hdf,h1⟩ := splitPair (hc 1) hd1
  have hAc : B 0 \ {c} = {a,b} := by
    rw [h0,insert_sdiff_of_notMem _ (by simpa using hac : a ∉ ({c} : Set α)),
      insert_sdiff_of_notMem _ (by simpa using hbc : b ∉ ({c} : Set α))]
    simp
  rw [hAc] at hA
  have hdb : d ≠ b := by
    intro heq
    have hcard := hA.encard_eq_eRank.trans ((hB 0).encard_eq_eRank.symm.trans (hc 0))
    rw [heq,insert_comm b a,insert_eq_of_mem (Set.mem_singleton b)] at hcard
    have htwo := Set.encard_eq_two.mpr ⟨a,b,hab,rfl⟩
    rw [htwo] at hcard
    norm_num at hcard
  rw [hdf] at hD
  obtain ⟨g,hg,hC,hG⟩ := swapPair hA (hB 2) (show b ∈ ({d,a,b} : Set α) by simp)
  obtain ⟨i,j,hij,h2⟩ := splitPair (hc 2) hg
  have hDb : ({d,a,b} : Set α) \ {b} = {d,a} := by
    rw [insert_sdiff_of_notMem _ (by simpa using hdb : d ∉ ({b} : Set α)),
      insert_sdiff_of_notMem _ (by simpa using hab : a ∉ ({b} : Set α))]
    simp
  rw [hDb] at hC
  rw [hij] at hG
  let v : Label → α := ![a,b,c,d,e,f,g,i,j]
  have triple (x : ℕ) : v '' (tr x : Set Label) =
      {v (digit x 0),v (digit x 1),v (digit x 2)} := by
    simp [tr,image_insert_eq]
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · intro l
    fin_cases l
    · change v '' (tr 12 : Set Label) = B 0
      rw [triple]; exact h0.symm
    · change v '' (tr 345 : Set Label) = B 1
      rw [triple]; exact h1.symm
    · change v '' (tr 678 : Set Label) = B 2
      rw [triple]; exact h2.symm
  · rw [triple]
    change M.IsBase {a,b,d}
    rwa [insert_comm d a,Set.pair_comm d b] at hA
  · rw [triple]; exact hD
  · rw [triple]
    change M.IsBase {a,d,g}
    rwa [insert_comm g d,Set.pair_comm g a,insert_comm d a] at hC
  · rw [triple]; exact hG

end RankThree


namespace RankThree
open Set Matroid

lemma threeRange {α : Type*} (f : Fin 3 → α) : Set.range f = {f 0,f 1,f 2} := by
  ext x
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem rota {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ A : Fin 3 → Fin 3 → α, (∀ i, Set.range (A i) = B i) ∧
      ∀ j, M.IsBase (Set.range fun i => A i j) := by
  have hc (i : Fin 3) : (B i).encard = 3 := (hB i).encard_eq_eRank.trans hr
  obtain ⟨v,hv,b13,b245,b36,b178⟩ := normalized M B hc hB
  have b345 : basisOn M v (tr 345) := by
    refine ⟨?_,by decide +kernel⟩
    change M.IsBase (v '' (row 1 : Set Label))
    rw [hv]
    exact hB _
  have b678 : basisOn M v (tr 678) := by
    refine ⟨?_,by decide +kernel⟩
    change M.IsBase (v '' (row 2 : Set Label))
    rw [hv]
    exact hB _
  by_contra hn
  apply conflict (basisOn M v) (exchange_image M hr v) b345 b678
    ⟨b13,by decide +kernel⟩ ⟨b245,by decide +kernel⟩
    ⟨b36,by decide +kernel⟩ ⟨b178,by decide +kernel⟩
  intro a b c hs ha hb hc'
  let cols : Fin 3 → ℕ := ![a,b,c]
  let A (i j : Fin 3) := v (digit (cols j) i)
  apply hn
  refine ⟨A,?_,?_⟩
  · intro i
    rw [threeRange,← hv i,← hs i]
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
    rfl
  · intro j
    have h : basisOn M v (tr (cols j)) := by
      fin_cases j
      · exact ha
      · exact hb
      · exact hc'
    rw [threeRange]
    have h := h.1
    unfold tr at h
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton] at h
    exact h

end RankThree

theorem OMA.solution : OMA.R_wp_rota_s_basis_conjecture_R1_H2_R2.H1 := RankThree.rota

