import OMAReductions.R_BusyBeaver_BB_5_R1_H2_R1_H1_R1

/-! The two-state phase either stops within six steps, escapes
to a third state, stays in a closed submachine or repeats a
short computation with one side of the tape left arbitrary. -/

namespace TwoState
open Turing Turing.BusyBeaver

abbrev TM := Machine (Fin 2) (Fin 5)
abbrev Side := ListBlank (Fin 2)
abbrev Config := Cfg (Fin 2) (Fin 5)
abbrev run (M : TM) (n : ℕ) := M.multiStep (Machine.init []) n

lemma drift {M : TM} (f : Side → Config) {m : ℕ} {u : Side}
    (init : run M m = some (f u)) (d : ℕ) (hd : 0 < d)
    (step : ∀ n L, run M n = some (f L) → ∃ R, run M (n+d) = some (f R)) :
    ¬ M.IsHalting := by
  intro hh
  obtain ⟨k,hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp hh
  have far (j : ℕ) : ∃ n ≥ j, ∃ L, run M n = some (f L) := by
    induction j with
    | zero => exact ⟨m,Nat.zero_le _,_,init⟩
    | succ j ih =>
      obtain ⟨n,hn,L,hl⟩ := ih
      exact ⟨n+d,by omega,step n L hl⟩
  obtain ⟨n,hn,L,hl⟩ := far (k+1)
  have he : run M n = none := Machine.multiStep_eq_none_mono hk hn
  rw [hl] at he
  contradiction

lemma blank_head : (default : Side).head = 0 := rfl
lemma blank_tail : (default : Side).tail = default := rfl

variable {M : TM} {b c : Fin 2}

lemma start (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b Dir.left)) :
    run M 2 = some ⟨some 0,⟨1,default,(default:Side).cons b⟩⟩ := by
  unfold run
  rw [Machine.multiStep_succ,BB5Branch1RB.step1_cfg M ha]
  simp only [Option.bind_some,Machine.step,hb,Option.map_some,Tape.write,Tape.move,
    ListBlank.head_cons,ListBlank.tail_cons]

lemma right (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b Dir.right)) : ¬M.IsHalting := by
  apply drift (m:=0) (u:=default) (fun L => ⟨some 0,⟨0,L,default⟩⟩) rfl 2 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,Option.map_some,Tape.write,Tape.move,
    blank_head,blank_tail]
  exact ⟨_,rfl⟩

lemma sweep_left (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b Dir.left))
    (hc : M 0 1 = some (some 0, Stmt.write 0 Dir.left)) : ¬M.IsHalting := by
  apply drift (u:=(default:Side).cons b) (fun R => ⟨some 0,⟨1,default,R⟩⟩) (start ha hb)
    3 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,hc,Option.map_some,Tape.write,Tape.move,
    blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨_,rfl⟩

lemma skip_left (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write 0 Dir.left))
    (hc : M 0 1 = some (some 1, Stmt.write c Dir.left)) : ¬M.IsHalting := by
  apply drift (u:=(default:Side).cons 0) (fun R => ⟨some 0,⟨1,default,R⟩⟩) (start ha hb)
    4 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,hc,Option.map_some,Tape.write,Tape.move,
    blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨_,rfl⟩

lemma right_zero (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write 0 Dir.left))
    (hc : M 0 1 = some (some 0, Stmt.write c Dir.right)) : ¬M.IsHalting := by
  apply drift (u:=default) (fun L => ⟨some 0,⟨1,L,(default:Side).cons 0⟩⟩) (start ha hb)
    3 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,hc,Option.map_some,Tape.write,Tape.move,
    blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨_,rfl⟩

lemma right_one (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write 1 Dir.left))
    (hc : M 0 1 = some (some 0, Stmt.write c Dir.right)) : ¬M.IsHalting := by
  apply drift (u:=default) (fun L => ⟨some 0,⟨1,L,(default:Side).cons 1⟩⟩) (start ha hb)
    4 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,hc,Option.map_some,Tape.write,Tape.move,
    blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨_,rfl⟩

lemma bounce_zero (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write 0 Dir.left))
    (hc : M 0 1 = some (some 1, Stmt.write 0 Dir.right)) : ¬M.IsHalting := by
  apply drift (u:=default) (fun _ => ⟨some 0,⟨1,default,(default:Side).cons 0⟩⟩) (start ha hb)
    4 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,ha,hb,hc,Option.map_some,Tape.write,Tape.move,
    ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨default,trivial⟩

lemma bounce_one (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write 0 Dir.left))
    (hc : M 0 1 = some (some 1, Stmt.write 1 Dir.right)) : ¬M.IsHalting := by
  apply drift (u:=default) (fun _ => ⟨some 0,⟨1,default,(default:Side).cons 0⟩⟩) (start ha hb)
    2 (by decide)
  intro n L h
  unfold run at *
  rw [Machine.multiStep_succ,Machine.multiStep_succ,h]
  simp only [Option.bind_some,Machine.step,hb,hc,Option.map_some,Tape.write,Tape.move,
    ListBlank.head_cons,ListBlank.tail_cons]
  exact ⟨default,trivial⟩

lemma closed (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b Dir.left))
    {i j : Fin 5} {s t : Stmt (Fin 2)} (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1)
    (hc : M 0 1 = some (some i,s)) (hd : M 1 1 = some (some j,t)) : ¬M.IsHalting := by
  suffices hh : ∀ n : ℕ, ∃ q : Fin 5, ∃ T : Tape (Fin 2),
      (q=0 ∨ q=1) ∧ run M n = some ⟨some q,T⟩ by
    rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
    intro n
    obtain ⟨_,_,_,he⟩ := hh (n+1)
    unfold run at he
    rw [he];rfl
  intro n
  induction n with
  | zero => exact ⟨0,_,Or.inl rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,⟨x,L,R⟩,hq,he⟩ := ih
    unfold run at *
    rw [Machine.multiStep_succ,he]
    have hx : x=0 ∨ x=1 := by omega
    rcases hq with rfl|rfl <;> rcases hx with rfl|rfl <;>
      simp only [Option.bind_some,Machine.step]
    · rw [ha];exact ⟨1,_,Or.inr rfl,rfl⟩
    · rw [hc];exact ⟨i,_,hi,rfl⟩
    · rw [hb];exact ⟨0,_,Or.inl rfl,rfl⟩
    · rw [hd];exact ⟨j,_,hj,rfl⟩

lemma late {n k : ℕ} (hn : n ≤ 5) {i : Fin 5} {L R : Side}
    (ht : run M n = some ⟨some i,⟨1,L,R⟩⟩) (hk : M.haltingNumber = k) (hl : 6 < k) :
    ∃ j s, M i 1 = some (some j,s) := by
  unfold run at ht
  cases h : M i 1 with
  | none =>
    have hv : M.multiStep (Machine.init []) (n+1) = none := by
      rw [Machine.multiStep_succ,ht];simp [Machine.step,h]
    have he := Machine.haltingNumber_def M n ⟨_,ht⟩ hv
    have hu : n=k := by exact_mod_cast he.symm.trans hk
    omega
  | some z =>
    obtain ⟨q,⟨c,d⟩⟩ := z
    cases q with
    | some j => exact ⟨_,_,rfl⟩
    | none =>
      let T := (⟨1,L,R⟩ : Tape (Fin 2))
      have hv : M.multiStep (Machine.init []) (n+1) =
          some ⟨none,(T.write c).move d⟩ := by
        rw [Machine.multiStep_succ,ht];simp [Machine.step,h,T]
      have he := Machine.haltingNumber_def M (n+1) ⟨_,hv⟩ (by
        rw [Machine.multiStep_succ,hv];rfl)
      have hu : n+1=k := by exact_mod_cast he.symm.trans hk
      omega

lemma visit (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b Dir.left))
    (hc : M 0 1 = some (some 0, Stmt.write 1 Dir.left) ∨
      (b=1 ∧ ∃ s, M 0 1 = some (some 1,s))) :
    ∃ n ≤ 5, ∃ L R : Side, run M n = some ⟨some 1,⟨1,L,R⟩⟩ := by
  have he := start ha hb
  unfold run at *
  rcases hc with h|⟨rfl,⟨c,d⟩,h⟩
  · refine ⟨4,by decide,?_⟩
    rw [Machine.multiStep_succ,Machine.multiStep_succ,he]
    simp only [Option.bind_some,Machine.step,h,ha,Option.map_some,Tape.write,Tape.move,
      blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
    exact ⟨_,_,rfl⟩
  cases d with
  | right =>
    refine ⟨3,by decide,?_⟩
    rw [Machine.multiStep_succ,he]
    simp only [Option.bind_some,Machine.step,h,Option.map_some,Tape.write,Tape.move,
      ListBlank.head_cons,ListBlank.tail_cons]
    exact ⟨_,_,rfl⟩
  | left =>
    refine ⟨5,by decide,?_⟩
    rw [Machine.multiStep_succ,Machine.multiStep_succ,Machine.multiStep_succ,he]
    simp only [Option.bind_some,Machine.step,h,hb,ha,Option.map_some,Tape.write,Tape.move,
      blank_head,blank_tail,ListBlank.head_cons,ListBlank.tail_cons]
    exact ⟨_,_,rfl⟩

lemma quick (M : TM) (b : Fin 2) (d : Dir)
    (ha : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (hb : M 1 0 = some (some 0, Stmt.write b d))
    (hA : d = Dir.left → ∀ q s, M 0 1 = some (some q,s) → q=0 ∨ q=1)
    (hB : d = Dir.left →
      (M 0 1 = some (some 0, Stmt.write 1 Dir.left) ∨
        (b=1 ∧ ∃ s, M 0 1 = some (some 1,s))) →
      ∀ q s, M 1 1 = some (some q,s) → q=0 ∨ q=1)
    (halt : M.IsHalting) (k : ℕ) (hk : M.haltingNumber = k) : k ≤ 6 := by
  by_contra! hlarge
  cases d with
  | right => exact right ha hb halt
  | left =>
    obtain ⟨i,⟨c,d⟩,h⟩ := late (by decide : 2≤5) (start ha hb) hk hlarge
    have hi := hA rfl _ _ h
    suffices reaches : M 0 1 = some (some 0, Stmt.write 1 Dir.left) ∨
        (b=1 ∧ ∃ s, M 0 1 = some (some 1,s)) by
      obtain ⟨n,hn,_,_,he⟩ := visit ha hb reaches
      obtain ⟨j,t,ht⟩ := late hn he hk hlarge
      exact closed ha hb hi (hB rfl reaches _ _ ht) h ht halt
    rcases hi with rfl|rfl
    · cases d with
      | left =>
        rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
        · exact (sweep_left ha hb h halt).elim
        · exact Or.inl h
      | right =>
        rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
        · exact (right_zero ha hb h halt).elim
        · exact (right_one ha hb h halt).elim
    · rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
      · cases d with
        | left => exact (skip_left ha hb h halt).elim
        | right =>
          rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
          · exact (bounce_zero ha hb h halt).elim
          · exact (bounce_one ha hb h halt).elim
      exact Or.inr ⟨rfl,_,h⟩

end TwoState

theorem OMA.solution : OMA.R_BusyBeaver_BB_5_R1_H2_R1_H1_R1.H1 := TwoState.quick
