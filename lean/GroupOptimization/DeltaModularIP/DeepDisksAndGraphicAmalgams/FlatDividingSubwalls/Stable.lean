import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Network

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

variable {p t : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

def flatDividingSubwalls_aux_trial (r : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (R : flatDividingSubwalls_aux_inp r → Prop) :=
  flatDividingSubwalls_aux_schedule r P (fun i m ↦ P i m ∧ m 2 = 1 ∧ (m 3 = 0 ↔ R i))

-- The family of translates and the subsets of a bounded deletion
-- set are finite before the graph is supplied. Only the tests and
-- the successful output computation depend on the graph.
theorem flatDividingSubwalls_aux_schedule.first {ι : Type} (L : Finset ι)
    (R : ι → flatDividingSubwalls_aux_inp r → Prop)
    (test : ∀ j ∈ L, flatDividingSubwalls_aux_trial r P (R j))
    (emit : ∀ j ∈ L, flatDividingSubwalls_aux_schedule r (fun i m ↦ P i m ∧ R j i) (flatDividingSubwalls_aux_accepted p t h)) :
    flatDividingSubwalls_aux_schedule r (fun i m ↦ P i m ∧ ∃ j ∈ L, R j i) (flatDividingSubwalls_aux_accepted p t h) := by
  induction L using Finset.induction_on with
  | empty =>
    apply flatDividingSubwalls_aux_pass.schedule
    apply flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle
    rintro i m ⟨_,j,hj,_⟩
    simp at hj
  | @insert j L fresh ih =>
    have member := Finset.mem_insert_self j L
    have check : flatDividingSubwalls_aux_schedule r P (fun i m ↦ P i m ∧ m 2 = 1 ∧ (m 3 = 0 ↔ R j i)) :=
      test j member
    have rest := ih (fun k hk ↦ test k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ emit k (Finset.mem_insert_of_mem hk))
    refine (check.restrict (fun i ↦ ∃ k ∈ insert j L, R k i)).seq ?_
    apply flatDividingSubwalls_aux_schedule.branch (fun _ _ pre ↦ pre.1.2.1)
    · apply (emit j member).strengthen
      rintro i m ⟨⟨⟨a,_,flag⟩,_⟩,yes⟩
      exact ⟨a,flag.mp yes⟩
    apply rest.strengthen
    rintro i m ⟨⟨⟨a,_,flag⟩,k,mem,hit⟩,no⟩
    rcases Finset.mem_insert.mp mem with eq|keep
    · subst k
      exact (no (flag.mpr hit)).elim
    exact ⟨a,k,keep,hit⟩

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {S T : flatDividingSubwalls_aux_inp r → Prop}

def flatDividingSubwalls_aux_scratch (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) :=
  ∀ i m, P i m → m 2 = 1 ∧ ∀ v, v ≤ 2 → P i (update m 3 v)

theorem flatDividingSubwalls_aux_trial.congr (a : flatDividingSubwalls_aux_trial r P S) (eq : ∀ i, S i ↔ T i) :
    flatDividingSubwalls_aux_trial r P T := by
  unfold flatDividingSubwalls_aux_trial at a ⊢
  exact a.weaken fun i _ z ↦ ⟨z.1,z.2.1,z.2.2.trans (eq i)⟩

private theorem flatDividingSubwalls_aux_trial.trivial (free : flatDividingSubwalls_aux_scratch P) :
    flatDividingSubwalls_aux_trial r P (fun _ ↦ True) := by
  apply flatDividingSubwalls_aux_pass.schedule
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_fast.minus 3 2 2)
  intro i m pre
  obtain ⟨one,set⟩ := free i m pre
  simp only [tsub_self]
  exact ⟨set 0 (Nat.zero_le _),one,by simp⟩

-- A failure skips the rest of a conjunction. Only the flag register
-- is changed between the two computations.
theorem flatDividingSubwalls_aux_trial.and (free : flatDividingSubwalls_aux_scratch P)
    (a : flatDividingSubwalls_aux_trial r P S) (b : flatDividingSubwalls_aux_trial r P T) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ S i ∧ T i) := by
  unfold flatDividingSubwalls_aux_trial at a b ⊢
  obtain ⟨C,c,d,run⟩ := b
  let normalize (m : flatDividingSubwalls_aux_mem) :=
    if m 3 < m 2 then m else update m 3 (m 2 + m 2)
  have cheap : flatDividingSubwalls_aux_fast normalize := flatDividingSubwalls_aux_fast.unless 3 2 (flatDividingSubwalls_aux_fast.plus 3 2 2)
  have norm : flatDividingSubwalls_aux_pass r (fun i m ↦ P i m ∧ m 2 = 1 ∧ (m 3 = 0 ↔ S i))
      (fun i m ↦ P i m ∧ m 2 = 1 ∧ (m 3 = 0 ↔ S i) ∧ (m 3 = 0 ∨ m 3 = 2)) := by
    apply flatDividingSubwalls_aux_pass.fixed cheap
    rintro i m ⟨p,one,ok⟩
    unfold normalize
    split
    · exact ⟨p,one,ok,.inl (by omega)⟩
    rename_i miss
    have no : ¬ S i := fun h ↦ miss (by rw [ok.mpr h,one]; decide)
    rw [one]
    exact ⟨(free i m p).2 2 le_rfl,one,by simp [no],.inr (by simp)⟩
  refine (a.seq norm.schedule).seq ?_
  refine ⟨flatDividingSubwalls_aux_skip 2 3 C,c+1,d+1,?_⟩
  rintro i n m lo b ⟨p,one,flag,bit⟩
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have up : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have inc : n^d ≤ n^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have time : 1 ≤ (i.u+1)*(i.m+i.u+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rcases bit with yes|no
  · obtain ⟨w,s,bw,h,unit,last⟩ := run i lo b p
    refine ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.enter (b.up up) (show m 3 ≤ m 2 by omega)
      (flatDividingSubwalls_aux_more s inc)) ?_,bw.up inc,h,unit,last.trans (and_iff_right (flag.mp yes)).symm⟩
    rw [Nat.succ_mul c,add_mul]
    omega
  have fail : ¬ S i := fun h ↦ by have := flag.mpr h; omega
  exact ⟨m,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.skip (b.up up) (show m 2 < m 3 by omega)) (by rw [Nat.succ_mul c,add_mul]; omega),
    b.up up,p,one,by simp [no,fail]⟩

theorem flatDividingSubwalls_aux_trial.all {ι : Type} [Finite ι] (free : flatDividingSubwalls_aux_scratch P)
    {R : ι → flatDividingSubwalls_aux_inp r → Prop} (each : ∀ j, flatDividingSubwalls_aux_trial r P (R j)) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ∀ j, R j i) := by
  let _ := Fintype.ofFinite ι
  suffices all : ∀ L : Finset ι, flatDividingSubwalls_aux_trial r P (fun i ↦ ∀ j ∈ L, R j i) by
    exact (all Finset.univ).congr fun _ ↦ by simp
  intro L
  induction L using Finset.induction_on with
  | empty => exact (flatDividingSubwalls_aux_trial.trivial free).congr fun _ ↦ by simp
  | @insert j L _ ih => exact (flatDividingSubwalls_aux_trial.and free (each j) ih).congr fun _ ↦ by simp

end

section

open Set

variable {u m B : ℕ} {Γ : Graph (Fin u) (Fin m)}
  {M z : flatDividingSubwalls_aux_mem} {W : Wall Γ (h+1)} {H : Wall Γ r} {A : Set (Fin m)} {c : Fin 4 → Fin u}

theorem flatDividingSubwalls_aux_readyWall.up (a : flatDividingSubwalls_aux_readyWall H W A c B M) {b} (le : B ≤ b) :
    flatDividingSubwalls_aux_readyWall H W A c b M := by
  have net : flatDividingSubwalls_aux_network Γ A b M :=
    ⟨a.net.one,a.net.two,a.net.width,a.net.start,a.net.vertices,a.net.edges,
      a.net.low,a.net.edgeSpace,a.net.room.trans le,a.net.tail,a.net.head,a.net.flags⟩
  exact ⟨net,a.bound.up le,a.zero,a.seed,a.mask,a.args,a.fresh,a.room.trans le,
    a.pointer,a.blank⟩

-- The pointer to the first unused cell is raised beyond the entire
-- area touched by the call. No clearing pass over that area is needed.
def flatDividingSubwalls_aux_nextSpace (d : ℕ) (z : flatDividingSubwalls_aux_mem) :=
  update z 38 ((z 37)^(d+1))

private theorem flatDividingSubwalls_aux_nextSpaceFast (d : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_nextSpace d) := by
  induction d with
  | zero =>
    have f := (flatDividingSubwalls_aux_fast.minus 38 2 2).comp (flatDividingSubwalls_aux_fast.plus 38 37 38)
    unfold flatDividingSubwalls_aux_nextSpace
    simpa [flatDividingSubwalls_aux_nextSpace] using f
  | succ d ih =>
    have f := ih.comp (flatDividingSubwalls_aux_fast.times 38 38 37)
    unfold flatDividingSubwalls_aux_nextSpace
    simpa [flatDividingSubwalls_aux_nextSpace,pow_succ] using f

def flatDividingSubwalls_aux_close (d : ℕ) (z : flatDividingSubwalls_aux_mem) :=
  let z := flatDividingSubwalls_aux_nextSpace (d+1) z
  let z := update z 38 (z 38 + z 37)
  let z := update z 3 (z (z 37))
  update z 3 (z 3 + z 36)

theorem flatDividingSubwalls_aux_closeFast (d : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_close d) :=
  (((flatDividingSubwalls_aux_nextSpaceFast (d+1)).comp (flatDividingSubwalls_aux_fast.plus 38 38 37)).comp
    (flatDividingSubwalls_aux_fast.load 3 37)).comp (flatDividingSubwalls_aux_fast.plus 3 3 36)

def flatDividingSubwalls_aux_space (m : flatDividingSubwalls_aux_mem) :=
  (∀ j, j ≠ 3 → m j ≤ m 38) ∧ ∀ j, m 38 ≤ j → m j = 0

private theorem flatDividingSubwalls_aux_closeSpec (d : ℕ) (a : flatDividingSubwalls_aux_readyWall H W A c ((M 37)^2) M)
    (s : flatDividingSubwalls_aux_checkedWall H W A ((M 37)^(d+2)) M z) :
    let w := flatDividingSubwalls_aux_close d z
    flatDividingSubwalls_aux_space w ∧ M 19 < w 38 ∧ (w 3 = 0 ↔ W.flat A ∧ dividing H W A) ∧
    ∀ j, (j < 19 ∨ 38 < j ∧ j < M 26) → j ≠ 3 → w j = M j := by
  intro w
  have low := a.net.lo
  have fresh := a.fresh
  have base := a.pointer
  have pt : z 37 = M 37 := s.keep _ (by omega) (by decide) (by decide) (by decide) (by omega)
  have addr : w 38 = (M 37)^(d+2) + M 37 := by simp [w,flatDividingSubwalls_aux_close,flatDividingSubwalls_aux_nextSpace,pt]
  have stable (j : ℕ) (hj : j ≠ 3) (ne : j ≠ 38) : w j = z j := by
    simp [w,flatDividingSubwalls_aux_close,flatDividingSubwalls_aux_nextSpace,hj,ne]
  refine ⟨⟨?_,?_⟩,by omega,?_,?_⟩
  · intro j hj
    by_cases eq : j = 38
    · exact le_of_eq (congrArg w eq)
    rw [stable j hj eq,addr]
    exact (s.bound j).trans (Nat.le_add_right _ _)
  · intro j hj
    change w 38 ≤ j at hj
    rw [stable j (by omega) (by omega)]
    exact s.clear j (by omega)
  · have far : z 37 ≠ 38 := by omega
    have bit : w 3 = z (z 37) + z 36 := by simp [w,flatDividingSubwalls_aux_close,flatDividingSubwalls_aux_nextSpace,far]
    rw [bit,Nat.add_eq_zero_iff,s.flat,s.div]
  intro j hj ne
  rw [stable j ne (by omega)]
  exact s.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)

end

section

open Set

-- Data retained by every test include the original arrays and the
-- columns placed below the scratch area for compass membership.
def flatDividingSubwalls_aux_retain (M w : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_space w ∧ M 19 < w 38 ∧
    ∀ j, (j < 19 ∨ 38 < j ∧ j < M 26) → j ≠ 3 → w j = M j

def flatDividingSubwalls_aux_siteReady {i : flatDividingSubwalls_aux_inp r} (P : flatDividingSubwalls_aux_mem → Prop)
    (W : Wall i.G (h+1)) (A : Set (Fin i.m)) (M : flatDividingSubwalls_aux_mem) :=
  (∃ c, W.corners c ∧ flatDividingSubwalls_aux_readyWall i.H W A c ((M 37)^2) M) ∧
    ∀ w, flatDividingSubwalls_aux_retain M w → P w

theorem flatDividingSubwalls_aux_trial.wall {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (sub : ∀ i, subwall i.H (W i))
    (setup : flatDividingSubwalls_aux_schedule r P (fun i ↦ flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i))) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ (W i).flat (A i) ∧ dividing i.H (W i) (A i)) := by
  obtain ⟨C,a,d,run⟩ := flatDividingSubwalls_aux_checkWall
  let done := fun (i : flatDividingSubwalls_aux_inp r) (z : flatDividingSubwalls_aux_mem) ↦
    ∃ M, flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M ∧
      flatDividingSubwalls_aux_checkedWall i.H (W i) (A i) ((M 37)^(d+2)) M z
  have check : flatDividingSubwalls_aux_schedule r (fun i ↦ flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i)) done := by
    refine ⟨C,a,(d+2)*(d+1),?_⟩
    intro i n M lo b p
    obtain ⟨c,hc,site⟩ := p.1
    have low := site.net.low
    have gap := site.net.edgeSpace
    have space := site.fresh
    have addr := site.pointer
    have high : i.u+i.m+2 ≤ M 37 := by omega
    have inc : (M 37)^2 ≤ (M 37)^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
    have wide : (i.u+i.m+2)^d ≤ (M 37)^(d+2) :=
      (Nat.pow_le_pow_left high d).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨z,s,k⟩ := run (sub i) hc (site.up inc) wide
    have le := Nat.pow_le_pow_left (b 37) (d+2)
    have pos : 0 < n := by unfold flatDividingSubwalls_aux_origin at lo; omega
    have larger : n^(d+2) ≤ (n^(d+2))^(d+1) := Nat.le_self_pow (by omega) _
    have cap := (Nat.pow_le_pow_left le d).trans
      (Nat.pow_le_pow_right (show 0 < n^(d+2) by positivity) (Nat.le_succ d))
    rw [pow_mul]
    exact ⟨z,flatDividingSubwalls_aux_more s cap,k.bound.up (le.trans larger),M,p,k⟩
  refine (setup.seq check).seq (flatDividingSubwalls_aux_pass.schedule (flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_closeFast d) ?_))
  rintro i z ⟨M,⟨⟨c,_,site⟩,restore⟩,answer⟩
  obtain ⟨free,big,flag,keep⟩ := flatDividingSubwalls_aux_closeSpec d site answer
  exact ⟨restore _ ⟨free,big,keep⟩,(keep 2 (.inl (by decide)) (by decide)).trans site.net.one,flag⟩

end

section

-- Constant-time expressions in a row of the input or an auxiliary
-- table. Cell 19 is the accumulator and 20 holds a saved operand.
-- On return, all memory except the accumulator has its original value.
structure flatDividingSubwalls_aux_stack (M w : flatDividingSubwalls_aux_mem) : Prop where
  one : w 2 = 1
  tmp : w 20 = 0
  big : 38 < w 38
  inc : M 38 ≤ w 38
  fixed : ∀ j, j < M 38 → j ≠ 19 → j ≠ 20 → j ≠ 38 → w j = M j
  spare : ∀ j, w 38 ≤ j → w j = 0

def flatDividingSubwalls_aux_key {Ω : Type} (P : Ω → flatDividingSubwalls_aux_mem → Prop) (x : Ω → ℕ) :=
  ∃ f, flatDividingSubwalls_aux_fast f ∧ ∀ i M w, P i M → flatDividingSubwalls_aux_stack M w → f w = update w 19 (x i)

private def flatDividingSubwalls_aux_saveKey (w : flatDividingSubwalls_aux_mem) :=
  let w := update w (w 38) (w 19)
  update w 38 (w 38 + w 2)

private def flatDividingSubwalls_aux_popKey (op : ℕ → ℕ → ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 38 (w 38 - w 2)
  let w := update w 20 (w (w 38))
  let w := update w 19 (op (w 20) (w 19))
  let w := update w 20 (w 2 - w 2)
  update w (w 38) (w 20)

private theorem flatDividingSubwalls_aux_stack.save {M w : flatDividingSubwalls_aux_mem} (s : flatDividingSubwalls_aux_stack M w) (x : ℕ) :
    flatDividingSubwalls_aux_stack M (flatDividingSubwalls_aux_saveKey (update w 19 x)) := by
  have high := s.big
  have inc := s.inc
  have addr : flatDividingSubwalls_aux_saveKey (update w 19 x) 38 = w 38 + 1 := by
    simp [flatDividingSubwalls_aux_saveKey,s.one,show 38 ≠ w 38 by omega,show 2 ≠ w 38 by omega]
  have keep (j) (h : j ≠ w 38) (a : j ≠ 38) (b : j ≠ 19) :
      flatDividingSubwalls_aux_saveKey (update w 19 x) j = w j := by
    simp [flatDividingSubwalls_aux_saveKey,h,a,b]
  refine ⟨(keep 2 (by omega) (by decide) (by decide)).trans s.one,
    (keep 20 (by omega) (by decide) (by decide)).trans s.tmp,
    by omega,by omega,?_,?_⟩
  · intro j hj a b c
    exact (keep j (by omega) c a).trans (s.fixed _ hj a b c)
  intro j hj
  exact (keep j (by omega) (by omega) (by omega)).trans (s.spare j (by omega))

private theorem flatDividingSubwalls_aux_stack.pop {M w : flatDividingSubwalls_aux_mem} (s : flatDividingSubwalls_aux_stack M w)
    (op : ℕ → ℕ → ℕ) (x y : ℕ) :
    flatDividingSubwalls_aux_popKey op (update (flatDividingSubwalls_aux_saveKey (update w 19 x)) 19 y) =
      update w 19 (op x y) := by
  have high := s.big
  have h₂ : 2 ≠ w 38 := by omega
  have h₁₉ : 19 ≠ w 38 := by omega
  have h₂₀ : 20 ≠ w 38 := by omega
  have h₃₈ : 38 ≠ w 38 := by omega
  have zero := s.spare _ le_rfl
  funext j
  by_cases eq : j = w 38
  · subst j
    simp [flatDividingSubwalls_aux_popKey,flatDividingSubwalls_aux_saveKey,h₂,h₁₉,h₂₀,h₃₈,h₁₉.symm,s.one,zero]
  by_cases same : j = 38 ∨ j = 19 ∨ j = 20
  · rcases same with rfl|rfl|rfl <;>
      simp [flatDividingSubwalls_aux_popKey,flatDividingSubwalls_aux_saveKey,h₂,h₁₉,h₂₀,h₃₈,h₃₈.symm,h₁₉.symm,s.one,s.tmp]
  simp [flatDividingSubwalls_aux_popKey,flatDividingSubwalls_aux_saveKey,h₂,h₁₉,h₂₀,h₃₈,s.one,eq,
    show j ≠ 38 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega]

variable {Ω : Type} {P : Ω → flatDividingSubwalls_aux_mem → Prop} {x y : Ω → ℕ}

private theorem flatDividingSubwalls_aux_key.binary (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y)
    (op : ℕ → ℕ → ℕ) (alu : flatDividingSubwalls_aux_fast (fun w ↦ update w 19 (op (w 20) (w 19)))) :
    flatDividingSubwalls_aux_key P (fun i ↦ op (x i) (y i)) := by
  obtain ⟨f,hf,read⟩ := a
  obtain ⟨g,hg,read'⟩ := b
  open flatDividingSubwalls_aux_fast in
    have save : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_saveKey := (store 38 19).comp (plus 38 38 2)
    have pop : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_popKey op) :=
      ((((minus 38 38 2).comp (load 20 38)).comp alu).comp (minus 20 2 2)).comp (store 38 20)
    refine ⟨_,((hf.comp save).comp hg).comp pop,?_⟩
    intro i M w p s
    change flatDividingSubwalls_aux_popKey op (g (flatDividingSubwalls_aux_saveKey (f w))) = _
    rw [read i M w p s,read' i M _ p (s.save (x i)),s.pop]

theorem flatDividingSubwalls_aux_key.add (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_key P (fun i ↦ x i + y i) := a.binary b Nat.add (flatDividingSubwalls_aux_fast.plus 19 20 19)

theorem flatDividingSubwalls_aux_key.sub (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_key P (fun i ↦ x i - y i) := a.binary b Nat.sub (flatDividingSubwalls_aux_fast.minus 19 20 19)

theorem flatDividingSubwalls_aux_key.mul (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_key P (fun i ↦ x i * y i) := a.binary b Nat.mul (flatDividingSubwalls_aux_fast.times 19 20 19)

theorem flatDividingSubwalls_aux_key.const (k : ℕ) : flatDividingSubwalls_aux_key P (fun _ ↦ k) := by
  refine ⟨_,flatDividingSubwalls_aux_fast.literal 19 k (by decide),?_⟩
  intro i M w _ s
  simp [s.one]

theorem flatDividingSubwalls_aux_key.peek (a : flatDividingSubwalls_aux_key P x)
    (access : ∀ i m, P i m → x i < m 38 ∧ x i ≠ 19 ∧ x i ≠ 20 ∧ x i ≠ 38 ∧ m (x i) = y i) :
    flatDividingSubwalls_aux_key P y := by
  obtain ⟨f,hf,read⟩ := a
  refine ⟨_,hf.comp (flatDividingSubwalls_aux_fast.load 19 19),?_⟩
  intro i M w p s
  obtain ⟨lt,b,c,d,v⟩ := access i M p
  simp [read i M w p s,b,s.fixed _ lt b c d,v]

theorem flatDividingSubwalls_aux_key.congr (a : flatDividingSubwalls_aux_key P x) (eq : ∀ i, x i = y i) : flatDividingSubwalls_aux_key P y :=
  funext eq ▸ a

theorem flatDividingSubwalls_aux_key.pull {Δ : Type} {Q : Δ → flatDividingSubwalls_aux_mem → Prop} (a : flatDividingSubwalls_aux_key P x)
    (g : Δ → Ω) (sub : ∀ i m, Q i m → P (g i) m) :
    flatDividingSubwalls_aux_key Q (fun i ↦ x (g i)) := by
  obtain ⟨f,hf,read⟩ := a
  exact ⟨f,hf,fun i M w q s ↦ read (g i) M w (sub i M q) s⟩

end

section

variable {Ω : Type} {P : Ω → flatDividingSubwalls_aux_mem → Prop} {x y : Ω → ℕ} {R S : Ω → Prop}

def flatDividingSubwalls_aux_flag (p : Prop) : ℕ := if p then 1 else 0

def flatDividingSubwalls_aux_pred (P : Ω → flatDividingSubwalls_aux_mem → Prop) (R : Ω → Prop) :=
  flatDividingSubwalls_aux_key P (fun i ↦ flatDividingSubwalls_aux_flag (R i))

theorem flatDividingSubwalls_aux_pred.congr (a : flatDividingSubwalls_aux_pred P R) (e : ∀ i, R i ↔ S i) :
    flatDividingSubwalls_aux_pred P S := (funext fun i ↦ propext (e i)) ▸ a

theorem flatDividingSubwalls_aux_pred.pull {Δ : Type} {Q : Δ → flatDividingSubwalls_aux_mem → Prop} (a : flatDividingSubwalls_aux_pred P R)
    (g : Δ → Ω) (sub : ∀ i m, Q i m → P (g i) m) :
    flatDividingSubwalls_aux_pred Q (fun i ↦ R (g i)) := flatDividingSubwalls_aux_key.pull a g sub

theorem flatDividingSubwalls_aux_pred.const (p : Prop) : flatDividingSubwalls_aux_pred P (fun _ ↦ p) :=
  flatDividingSubwalls_aux_key.const (flatDividingSubwalls_aux_flag p)

theorem flatDividingSubwalls_aux_key.le (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_pred P (fun i ↦ x i ≤ y i) := by
  apply ((flatDividingSubwalls_aux_key.const 1).sub (a.sub b)).congr
  intro i
  unfold flatDividingSubwalls_aux_flag
  split <;> omega

theorem flatDividingSubwalls_aux_pred.neg (a : flatDividingSubwalls_aux_pred P R) : flatDividingSubwalls_aux_pred P (fun i ↦ ¬ R i) := by
  apply ((flatDividingSubwalls_aux_key.const 1).sub a).congr
  intro i
  by_cases h : R i <;> simp [flatDividingSubwalls_aux_flag,h]

theorem flatDividingSubwalls_aux_pred.and (a : flatDividingSubwalls_aux_pred P R) (b : flatDividingSubwalls_aux_pred P S) :
    flatDividingSubwalls_aux_pred P (fun i ↦ R i ∧ S i) := by
  apply (flatDividingSubwalls_aux_key.mul a b).congr
  intro i
  by_cases h : R i <;> simp [flatDividingSubwalls_aux_flag,h]

theorem flatDividingSubwalls_aux_pred.or (a : flatDividingSubwalls_aux_pred P R) (b : flatDividingSubwalls_aux_pred P S) :
    flatDividingSubwalls_aux_pred P (fun i ↦ R i ∨ S i) := by
  apply (a.neg.and b.neg).neg.congr
  intro i
  tauto

theorem flatDividingSubwalls_aux_key.eq (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_pred P (fun i ↦ x i = y i) :=
  ((a.le b).and (b.le a)).congr fun _ ↦ le_antisymm_iff.symm

theorem flatDividingSubwalls_aux_key.lt (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_pred P (fun i ↦ x i < y i) :=
  (b.le a).neg.congr fun _ ↦ not_le

theorem flatDividingSubwalls_aux_pred.choose (h : flatDividingSubwalls_aux_pred P R) (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    flatDividingSubwalls_aux_key P (fun i ↦ if R i then x i else y i) := by
  apply ((flatDividingSubwalls_aux_key.mul h a).add (flatDividingSubwalls_aux_key.mul h.neg b)).congr
  intro i
  by_cases r : R i <;> simp [r,flatDividingSubwalls_aux_flag]

theorem flatDividingSubwalls_aux_pred.finite {J : Type} [Finite J] (s : J → Ω → Prop)
    (a : ∀ j, flatDividingSubwalls_aux_pred P (s j)) : flatDividingSubwalls_aux_pred P (fun i ↦ ∀ j, s j i) := by
  let _ := Fintype.ofFinite J
  suffices h : ∀ T : Finset J, flatDividingSubwalls_aux_pred P (fun i ↦ ∀ j ∈ T, s j i) from
    (h Finset.univ).congr fun i ↦ by simp
  intro T
  induction T using Finset.induction_on with
  | empty => exact (flatDividingSubwalls_aux_pred.const True).congr fun _ ↦ by simp
  | @insert j T _ ih => exact ((a j).and ih).congr fun _ ↦ by simp

theorem flatDividingSubwalls_aux_pred.some {J : Type} [Finite J] (s : J → Ω → Prop)
    (a : ∀ j, flatDividingSubwalls_aux_pred P (s j)) : flatDividingSubwalls_aux_pred P (fun i ↦ ∃ j, s j i) :=
  (flatDividingSubwalls_aux_pred.finite (fun j i ↦ ¬ s j i) (fun j ↦ (a j).neg)).neg.congr fun _ ↦ by simp

-- A bounded family of alternatives can be read using a fixed sequence
-- of comparisons. Its cardinality is independent of the input graph.
theorem flatDividingSubwalls_aux_key.table {J : Type} [Finite J] {f : Ω → J}
    (test : ∀ j, flatDividingSubwalls_aux_pred P (fun i ↦ f i = j)) (v : J → ℕ) :
    flatDividingSubwalls_aux_key P (fun i ↦ v (f i)) := by
  let _ := Fintype.ofFinite J
  suffices h : ∀ T : Finset J, flatDividingSubwalls_aux_key P (fun i ↦ if f i ∈ T then v (f i) else 0) from
    (h Finset.univ).congr fun _ ↦ by simp
  intro T
  induction T using Finset.induction_on with
  | empty => exact (flatDividingSubwalls_aux_key.const 0).congr fun _ ↦ by simp
  | @insert j T _ ih =>
    apply ((test j).choose (flatDividingSubwalls_aux_key.const (v j)) ih).congr
    intro i
    by_cases eq : f i = j <;> simp [eq]

theorem flatDividingSubwalls_aux_pred.table {J : Type} [Finite J] {f : Ω → J}
    (test : ∀ j, flatDividingSubwalls_aux_pred P (fun i ↦ f i = j)) (v : J → Prop) :
    flatDividingSubwalls_aux_pred P (fun i ↦ v (f i)) := flatDividingSubwalls_aux_key.table test (fun j ↦ flatDividingSubwalls_aux_flag (v j))

private theorem flatDividingSubwalls_aux_stack.start {w : flatDividingSubwalls_aux_mem} (one : w 2 = 1) (tmp : w 20 = 0)
    (big : 38 < w 38) (free : ∀ j, w 38 ≤ j → w j = 0) : flatDividingSubwalls_aux_stack w w :=
  ⟨one,tmp,big,le_rfl,fun _ _ _ _ _ ↦ rfl,free⟩

-- Save the destination while evaluating the new entry. Both temporary
-- cells are zero on return, and the stack pointer has its initial value.
private def flatDividingSubwalls_aux_putKey (w : flatDividingSubwalls_aux_mem) :=
  let w := update w 38 (w 38 - w 2)
  let w := update w 20 (w (w 38))
  let w := update w (w 20) (w 19)
  let w := update w 20 (w 2 - w 2)
  let w := update w (w 38) (w 20)
  update w 19 (w 20 + w 20)

private theorem flatDividingSubwalls_aux_putFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_putKey := by
  open flatDividingSubwalls_aux_fast in
    exact (((((minus 38 38 2).comp (load 20 38)).comp (store 20 19)).comp
      (minus 20 2 2)).comp (store 38 20)).comp (plus 19 20 20)

private theorem flatDividingSubwalls_aux_stack.put {w : flatDividingSubwalls_aux_mem} (s : flatDividingSubwalls_aux_stack w w) {a : ℕ}
    (lo : a ≠ 2) (p : a ≠ 19) (q : a ≠ 20) (r : a ≠ 38) (hi : a < w 38) (b : ℕ) :
    flatDividingSubwalls_aux_putKey (update (flatDividingSubwalls_aux_saveKey (update w 19 a)) 19 b) =
      update (update w 19 0) a b := by
  have high := s.big
  have h₂ : 2 ≠ w 38 := by omega
  have h₁₉ : 19 ≠ w 38 := by omega
  have h₂₀ : 20 ≠ w 38 := by omega
  have h₃₈ : 38 ≠ w 38 := by omega
  have zero := s.spare _ le_rfl
  have z : update (flatDividingSubwalls_aux_saveKey (update w 19 a)) 19 b =
      update (update (update w (w 38) a) 38 (w 38+1)) 19 b := by
    funext j
    by_cases x : j = 19
    · simp [x]
    simp [flatDividingSubwalls_aux_saveKey,h₂,h₃₈,s.one,x,Function.update_apply]
  rw [z]
  funext j
  by_cases e : j = a
  · subst j
    simp [flatDividingSubwalls_aux_putKey,h₂,h₁₉,h₂₀,h₃₈,h₁₉.symm,h₂₀.symm,h₃₈.symm,s.one,
      lo.symm,p,q,r,r.symm,show a ≠ w 38 by omega]
  by_cases j₀ : j = w 38 ∨ j = 19 ∨ j = 20 ∨ j = 38
  · rcases j₀ with rfl|rfl|rfl|rfl <;>
      simp [flatDividingSubwalls_aux_putKey,h₂,h₁₉,h₂₀,h₃₈,h₁₉.symm,h₂₀.symm,h₃₈.symm,s.one,s.tmp,zero,
        lo.symm,p.symm,q.symm,r.symm,show w 38 ≠ a by omega]
  simp [flatDividingSubwalls_aux_putKey,h₂,h₁₉,h₂₀,h₃₈,h₁₉.symm,h₂₀.symm,h₃₈.symm,s.one,e,lo.symm,r.symm,
    show j ≠ w 38 by omega,show j ≠ 38 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega]

theorem flatDividingSubwalls_aux_key.write (a : flatDividingSubwalls_aux_key P x) (b : flatDividingSubwalls_aux_key P y) :
    ∃ f, flatDividingSubwalls_aux_fast f ∧ ∀ i w, P i w → flatDividingSubwalls_aux_stack w w →
      x i ≠ 2 → x i ≠ 19 → x i ≠ 20 → x i ≠ 38 → x i < w 38 →
        f w = update (update w 19 0) (x i) (y i) := by
  obtain ⟨f,hf,read⟩ := a
  obtain ⟨g,hg,read'⟩ := b
  have save : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_saveKey := (flatDividingSubwalls_aux_fast.store 38 19).comp (flatDividingSubwalls_aux_fast.plus 38 38 2)
  refine ⟨_,((hf.comp save).comp hg).comp flatDividingSubwalls_aux_putFast,?_⟩
  intro i w p s lo a b c hi
  change flatDividingSubwalls_aux_putKey (g (flatDividingSubwalls_aux_saveKey (f w))) = _
  rw [read i w w p s,read' i w _ p (s.save (x i)),s.put lo a b c hi]

end

section

variable {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

structure flatDividingSubwalls_aux_heap (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) : Prop where
  loaded : flatDividingSubwalls_aux_loaded i w
  gap : flatDividingSubwalls_aux_origin i ≤ w 38
  spare : ∀ j, w 38 ≤ j → w j = 0

theorem flatDividingSubwalls_aux_heap.big {i : flatDividingSubwalls_aux_inp r} {w} (a : flatDividingSubwalls_aux_heap i w) : 38 < w 38 :=
  lt_of_lt_of_le (by unfold flatDividingSubwalls_aux_origin; omega) a.gap

theorem flatDividingSubwalls_aux_heap.stack {i : flatDividingSubwalls_aux_inp r} {w} (a : flatDividingSubwalls_aux_heap i w) (tmp : w 20 = 0) :
    flatDividingSubwalls_aux_stack w w := .start a.loaded.unit tmp a.big a.spare

theorem flatDividingSubwalls_aux_port.shorter (t : flatDividingSubwalls_aux_port) (i : flatDividingSubwalls_aux_inp r) : t.len i ≤ i.u+i.m := by
  have := flatDividingSubwalls_aux_numSteps i
  cases t <;> simp only [flatDividingSubwalls_aux_port.len] <;> omega

abbrev flatDividingSubwalls_aux_rowIndex (r : ℕ) (t : flatDividingSubwalls_aux_port) :=
  (i : flatDividingSubwalls_aux_inp r) × Fin (t.len i)

def flatDividingSubwalls_aux_rowAt (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (t : flatDividingSubwalls_aux_port)
    (z : flatDividingSubwalls_aux_rowIndex r t) (w : flatDividingSubwalls_aux_mem) :=
  P z.1 w ∧ w 21 = z.2.val

def flatDividingSubwalls_aux_scanAt (J : flatDividingSubwalls_aux_inp r → ℕ → flatDividingSubwalls_aux_mem → Prop) (t : flatDividingSubwalls_aux_port)
    (z : flatDividingSubwalls_aux_rowIndex r t) (w : flatDividingSubwalls_aux_mem) :=
  J z.1 z.2.val w ∧ w 21 = z.2.val

def flatDividingSubwalls_aux_tick (w : flatDividingSubwalls_aux_mem) (a v j : ℕ) :=
  update (update (update w 19 0) a v) 21 (j+1)

abbrev flatDividingSubwalls_aux_atPort {Ω : Type} (π : Ω → flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) :=
  (z : Ω) × Fin (t.len (π z))

def flatDividingSubwalls_aux_cursor {Ω : Type} (π : Ω → flatDividingSubwalls_aux_inp r) (J : Ω → ℕ → flatDividingSubwalls_aux_mem → Prop)
    (t : flatDividingSubwalls_aux_port) (z : flatDividingSubwalls_aux_atPort π t) (w : flatDividingSubwalls_aux_mem) :=
  J z.1 z.2.val w ∧ w 21 = z.2.val

-- A sweep can also be used inside a loop. On exit the bound on
-- the stored words has returned to its value on entry.
def flatDividingSubwalls_aux_sweep {Ω : Type} (π : Ω → flatDividingSubwalls_aux_inp r) (P Q : Ω → flatDividingSubwalls_aux_mem → Prop) :=
  ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ i {n m}, flatDividingSubwalls_aux_origin (π i) ≤ n → flatDividingSubwalls_aux_bound n m →
    P i m → ∃ w, flatDividingSubwalls_aux_runs A (n^(d+1)) m (c*((π i).u+(π i).m+1)) w ∧ flatDividingSubwalls_aux_bound n w ∧ Q i w

-- A sequential pass over one column. The word bound at the end of a
-- row is restored before the next row, so the exponent is independent
-- of the number of rows, even for indirect writes.
theorem flatDividingSubwalls_aux_sweep.scan {Ω : Type} {P Q : Ω → flatDividingSubwalls_aux_mem → Prop}
    (π : Ω → flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) (J : Ω → ℕ → flatDividingSubwalls_aux_mem → Prop)
    (a v : flatDividingSubwalls_aux_atPort π t → ℕ)
    (dst : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_cursor π J t) a) (src : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_cursor π J t) v)
    (start : ∀ i w, P i w → J i 0 (update (update w 20 0) 21 0))
    (data : ∀ i j w, J i j w → flatDividingSubwalls_aux_heap (π i) w)
    (room : ∀ z w, flatDividingSubwalls_aux_cursor π J t z w → a z ≠ 2 ∧ a z ≠ 19 ∧ a z ≠ 20 ∧
      a z ≠ 21 ∧ a z ≠ 38 ∧ a z < w 38 ∧ v z ≤ w 38)
    (step : ∀ z w, flatDividingSubwalls_aux_cursor π J t z w → J z.1 (z.2.val+1) (flatDividingSubwalls_aux_tick w (a z) (v z) z.2.val))
    (stop : ∀ i w, J i (t.len (π i)) w → Q i w) :
    flatDividingSubwalls_aux_sweep π P Q := by
  obtain ⟨f,fast,spec⟩ := dst.write src
  obtain ⟨A,c,d,run⟩ := fast.comp (flatDividingSubwalls_aux_fast.plus 21 21 2)
  obtain ⟨C,s,e,init⟩ := (flatDividingSubwalls_aux_fast.minus 20 2 2).comp (flatDividingSubwalls_aux_fast.minus 21 2 2)
  refine ⟨flatDividingSubwalls_aux_seq C (flatDividingSubwalls_aux_skip t.sizeReg 2 (flatDividingSubwalls_aux_repeatLT 21 t.sizeReg A)),s+c+2,d+e,?_⟩
  intro i n m lo b h
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have inc : n ≤ n^(d+e+1) := Nat.le_self_pow (by omega) _
  have cap : n^d ≤ n^(d+e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have cap' : n^e ≤ n^(d+e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have boot := (init pos b cap').1
  simp only [tsub_self] at boot
  let I (j : ℕ) (w : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound n w ∧ J i j w ∧ w 20 = 0 ∧ w 21 = j
  have first : I 0 (update (update m 20 0) 21 0) :=
    ⟨ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite b (Nat.zero_le _)) (Nat.zero_le _),start i m h,
      by simp,by simp⟩
  have loop (j : ℕ) (lt : j < t.len (π i)) (w) (hw : I j w) :
      ∃ u, flatDividingSubwalls_aux_runs A (n^(d+e+1)) w c u ∧ I (j+1) u := by
    obtain ⟨bound,inv,tmp,idx⟩ := hw
    let z : flatDividingSubwalls_aux_atPort π t := ⟨i,⟨j,lt⟩⟩
    have hz : flatDividingSubwalls_aux_cursor π J t z w := ⟨inv,idx⟩
    obtain ⟨un,acc,aux,ptr,reg,hi,le⟩ := room z w hz
    have base := data i j w inv
    have body := (run pos bound cap).1
    have eq : update (f w) 21 (f w 21 + f w 2) = flatDividingSubwalls_aux_tick w (a z) (v z) j := by
      rw [spec z w hz (base.stack tmp) un acc aux reg hi]
      simp [flatDividingSubwalls_aux_tick,ptr.symm,un.symm,idx,base.loaded.unit]
    dsimp only at body
    rw [eq] at body
    refine ⟨_,body,?_,step z w hz,?_,by simp [flatDividingSubwalls_aux_tick]⟩
    · have size := t.shorter (π i)
      unfold flatDividingSubwalls_aux_origin at lo
      exact ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite bound (Nat.zero_le _))
        (le.trans (bound 38))) (by omega)
    simp [flatDividingSubwalls_aux_tick,aux.symm,tmp]
  obtain ⟨u,hu,bu,done,_⟩ := flatDividingSubwalls_aux_counted (x := 21) (y := t.sizeReg) first
    (fun j _ w hw ↦ ⟨hw.1.up inc,hw.2.2.2,(data i j w hw.2.1).loaded.size t,
      (data i j w hw.2.1).loaded.unit⟩) loop
  refine ⟨u,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq boot hu) ?_,bu,stop i u done⟩
  have k := Nat.mul_le_mul_right (c+1) (t.shorter (π i))
  rw [Nat.mul_succ (s+c+2),Nat.mul_comm (s+c+2)]
  rw [show s+c+2 = (c+1)+(s+1) by omega, Nat.mul_add ((π i).u+(π i).m) (c+1) (s+1)]
  omega

theorem flatDividingSubwalls_aux_pass.scan (t : flatDividingSubwalls_aux_port) (J : flatDividingSubwalls_aux_inp r → ℕ → flatDividingSubwalls_aux_mem → Prop)
    (a v : flatDividingSubwalls_aux_rowIndex r t → ℕ)
    (dst : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J t) a) (src : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J t) v)
    (start : ∀ i w, P i w → J i 0 (update (update w 20 0) 21 0))
    (data : ∀ i j w, J i j w → flatDividingSubwalls_aux_heap i w)
    (room : ∀ z w, flatDividingSubwalls_aux_scanAt J t z w → a z ≠ 2 ∧ a z ≠ 19 ∧ a z ≠ 20 ∧
      a z ≠ 21 ∧ a z ≠ 38 ∧ a z < w 38 ∧ v z ≤ w 38)
    (step : ∀ z w, flatDividingSubwalls_aux_scanAt J t z w → J z.1 (z.2.val+1) (flatDividingSubwalls_aux_tick w (a z) (v z) z.2.val))
    (stop : ∀ i w, J i (t.len i) w → Q i w) :
    flatDividingSubwalls_aux_pass r P Q := by
  obtain ⟨A,c,d,run⟩ := flatDividingSubwalls_aux_sweep.scan (P := P) (Q := Q) id t J a v dst src start data room step stop
  refine ⟨A,c,d+1,?_⟩
  intro i n m lo bound p
  obtain ⟨w,h,b,q⟩ := run i lo bound p
  exact ⟨w,h,b.up (Nat.le_self_pow (by omega) _),q⟩

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}

-- Three temporary cells suffice for a row scan, in addition to the
-- flag register. The input and all permanent tables stay in place.
structure flatDividingSubwalls_aux_stable (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) : Prop where
  heap : ∀ i w, P i w → flatDividingSubwalls_aux_heap i w
  keep : ∀ i w z, P i w → (∀ j, j ≠ 3 → (j < 19 ∨ 21 < j) → z j = w j) → P i z

theorem flatDividingSubwalls_aux_stable.scratch (s : flatDividingSubwalls_aux_stable P) : flatDividingSubwalls_aux_scratch P :=
  fun i w p ↦ ⟨(s.heap i w p).loaded.unit,fun _ _ ↦
    s.keep i w _ p fun _ ne _ ↦ Function.update_of_ne ne _ _⟩

theorem flatDividingSubwalls_aux_stable.reset (s : flatDividingSubwalls_aux_stable P) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ w 3 = 0) := by
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_fast.minus 3 2 2)
  intro i w p
  simp only [tsub_self]
  exact ⟨(s.scratch i w p).2 _ (by decide),by simp⟩

theorem flatDividingSubwalls_aux_stable.row (s : flatDividingSubwalls_aux_stable P) (t : flatDividingSubwalls_aux_port) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (fun z ↦ z.2.val) := by
  apply (flatDividingSubwalls_aux_key.const 21).peek
  rintro z w ⟨p,idx⟩
  have := (s.heap _ _ p).big
  exact ⟨by omega,by decide,by decide,by decide,idx⟩

def flatDividingSubwalls_aux_upto (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (F : flatDividingSubwalls_aux_inp r → ℕ → ℕ)
    (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (w : flatDividingSubwalls_aux_mem) := P i w ∧ w 3 = F i k

theorem flatDividingSubwalls_aux_pass.fold (s : flatDividingSubwalls_aux_stable P) (t : flatDividingSubwalls_aux_port) (F : flatDividingSubwalls_aux_inp r → ℕ → ℕ)
    (zero : ∀ i, F i 0 = 0)
    (small : ∀ i k, k ≤ t.len i → F i k ≤ flatDividingSubwalls_aux_origin i)
    (step : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) (fun z ↦ F z.1 (z.2.val+1))) :
    flatDividingSubwalls_aux_pass r P (fun i ↦ flatDividingSubwalls_aux_upto P F i (t.len i)) := by
  apply s.reset.seq
  apply flatDividingSubwalls_aux_pass.scan t (flatDividingSubwalls_aux_upto P F) _ _ (flatDividingSubwalls_aux_key.const 3) step
  · rintro i w ⟨p,eq⟩
    refine ⟨s.keep i w _ p ?_,by simp [eq,zero]⟩
    intro j _ rng
    simp [show j ≠ 20 by omega,show j ≠ 21 by omega]
  · exact fun _ _ _ p ↦ s.heap _ _ p.1
  · intro z w p
    have a := s.heap _ _ p.1.1
    have big := a.big
    exact ⟨by decide,by decide,by decide,by decide,by decide,by omega,
      (small _ _ z.2.isLt).trans a.gap⟩
  · intro z w p
    refine ⟨s.keep z.1 w _ p.1.1 ?_,by simp [flatDividingSubwalls_aux_tick]⟩
    intro j ne rng
    simp [flatDividingSubwalls_aux_tick,ne,show j ≠ 19 by omega,show j ≠ 21 by omega]
  exact fun _ _ p ↦ p

theorem flatDividingSubwalls_aux_key.foldRead (s : flatDividingSubwalls_aux_stable P) (t : flatDividingSubwalls_aux_port)
    (F : flatDividingSubwalls_aux_inp r → ℕ → ℕ) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) (fun z ↦ F z.1 z.2.val) := by
  apply (flatDividingSubwalls_aux_key.const 3).peek
  intro z w h
  have big := (s.heap _ _ h.1.1).big
  exact ⟨by omega,by decide,by decide,by decide,h.1.2⟩

theorem flatDividingSubwalls_aux_key.inFold {x : flatDividingSubwalls_aux_rowIndex r t → ℕ} (a : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) x)
    (F : flatDividingSubwalls_aux_inp r → ℕ → ℕ) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) x :=
  a.pull id fun _ _ p ↦ ⟨p.1.1,p.2⟩

-- Each row is tested once. The flag is set as soon as a counterexample
-- occurs and remains set for the rest of the scan.
theorem flatDividingSubwalls_aux_trial.every (s : flatDividingSubwalls_aux_stable P) {R : flatDividingSubwalls_aux_rowIndex r t → Prop}
    (check : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) R) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ ∀ j, R ⟨i,j⟩) := by
  let bad (i : flatDividingSubwalls_aux_inp r) (k : ℕ) := ∃ j : Fin (t.len i), j.val < k ∧ ¬ R ⟨i,j⟩
  let F i k := flatDividingSubwalls_aux_flag (bad i k)
  have step : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) (fun z ↦ F z.1 (z.2.val+1)) := by
    have a : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) (fun z ↦ bad z.1 z.2.val) :=
      flatDividingSubwalls_aux_key.foldRead s t F
    have b : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) R := flatDividingSubwalls_aux_key.inFold check F
    apply (a.or b.neg).congr (S := fun z ↦ bad z.1 (z.2.val+1))
    rintro ⟨i,j⟩
    constructor
    · rintro (⟨k,lt,h⟩|h)
      · exact ⟨k,lt.trans (Nat.lt_succ_self _),h⟩
      exact ⟨j,Nat.lt_succ_self _,h⟩
    rintro ⟨k,lt,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with e|e
    · exact .inl ⟨k,e,h⟩
    have same : k = j := Fin.ext e
    exact .inr (by rw [← same]; exact h)
  have init : ∀ i, F i 0 = 0 := by simp [F,flatDividingSubwalls_aux_flag,bad]
  have small : ∀ i k, k ≤ t.len i → F i k ≤ flatDividingSubwalls_aux_origin i := by
    intro i k _
    unfold F flatDividingSubwalls_aux_flag flatDividingSubwalls_aux_origin
    split <;> omega
  apply (flatDividingSubwalls_aux_pass.fold s t F init small step).schedule.weaken
  rintro i w ⟨p,eq⟩
  refine ⟨p,(s.heap _ _ p).loaded.unit,?_⟩
  rw [eq]
  simp [F,flatDividingSubwalls_aux_flag,bad,Fin.isLt]

end

section

open Set

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}

def flatDividingSubwalls_aux_prefixSize (X : Set (Fin n)) (k : ℕ) := {j ∈ X | j.val < k}.ncard

private theorem flatDividingSubwalls_aux_prefixSize.zero (X : Set (Fin n)) : flatDividingSubwalls_aux_prefixSize X 0 = 0 := by
  simp [flatDividingSubwalls_aux_prefixSize]

theorem flatDividingSubwalls_aux_prefixSize.le (X : Set (Fin n)) (k : ℕ) : flatDividingSubwalls_aux_prefixSize X k ≤ n := by
  simpa [flatDividingSubwalls_aux_prefixSize] using (ncard_le_ncard (subset_univ {j ∈ X | j.val < k}))

private theorem flatDividingSubwalls_aux_prefixSize.next (X : Set (Fin n)) (j : Fin n) :
    flatDividingSubwalls_aux_prefixSize X (j.val+1) = flatDividingSubwalls_aux_prefixSize X j.val + flatDividingSubwalls_aux_flag (j ∈ X) := by
  unfold flatDividingSubwalls_aux_prefixSize flatDividingSubwalls_aux_flag
  by_cases mem : j ∈ X
  · rw [ite_eq_left mem]
    have eq : {a ∈ X | a.val < j.val+1} = insert j {a ∈ X | a.val < j.val} := by
      ext a
      simp only [mem_setOf_eq,mem_insert_iff]
      by_cases h : a = j
      · simp [h,mem]
      have ne := mt Fin.ext h
      constructor
      · rintro ⟨m,lt⟩
        exact .inr ⟨m,by omega⟩
      intro e
      obtain ⟨m,lt⟩ := e.resolve_left h
      exact ⟨m,by omega⟩
    rw [eq,ncard_insert_of_notMem (by simp)]
  rw [ite_eq_right mem,add_zero]
  apply congrArg Set.ncard
  ext a
  simp only [mem_setOf_eq]
  by_cases eq : a = j
  · simp [eq,mem]
  have ne := mt Fin.ext eq
  exact and_congr_right fun _ ↦ by omega

theorem flatDividingSubwalls_aux_prefixSize.last (X : Set (Fin n)) : flatDividingSubwalls_aux_prefixSize X n = X.ncard := by
  simp [flatDividingSubwalls_aux_prefixSize,Fin.isLt]

def flatDividingSubwalls_aux_maskKey (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (t : flatDividingSubwalls_aux_port)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))) :=
  flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) (fun z ↦ z.2 ∈ X z.1)

theorem flatDividingSubwalls_aux_pass.card (s : flatDividingSubwalls_aux_stable P)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (a : flatDividingSubwalls_aux_maskKey P t X) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ w 3 = (X i).ncard) := by
  let F i := flatDividingSubwalls_aux_prefixSize (X i)
  have step : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) t) (fun z ↦ F z.1 (z.2.val+1)) :=
    ((flatDividingSubwalls_aux_key.foldRead s t F).add (flatDividingSubwalls_aux_key.inFold a F)).congr
      fun z ↦ (flatDividingSubwalls_aux_prefixSize.next (X z.1) z.2).symm
  have small (i k) (_ : k ≤ t.len i) : F i k ≤ flatDividingSubwalls_aux_origin i := by
    have := t.shorter i
    exact (flatDividingSubwalls_aux_prefixSize.le _ _).trans (by unfold flatDividingSubwalls_aux_origin; omega)
  have h := flatDividingSubwalls_aux_pass.fold s t F (fun _ ↦ flatDividingSubwalls_aux_prefixSize.zero _) small step
  unfold flatDividingSubwalls_aux_upto at h
  simpa only [F,flatDividingSubwalls_aux_prefixSize.last] using h

theorem flatDividingSubwalls_aux_trial.small (s : flatDividingSubwalls_aux_stable P)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (a : flatDividingSubwalls_aux_maskKey P t X) (k : ℕ) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ (X i).ncard < k) := by
  apply flatDividingSubwalls_aux_pass.schedule
  apply (flatDividingSubwalls_aux_pass.card s a).seq
  apply flatDividingSubwalls_aux_pass.fixed (((flatDividingSubwalls_aux_fast.literal 19 k (by decide)).comp
    (flatDividingSubwalls_aux_fast.plus 3 3 2)).comp (flatDividingSubwalls_aux_fast.minus 3 3 19))
  rintro i w ⟨p,size⟩
  have unit := (s.heap i w p).loaded.unit
  refine ⟨s.keep i w _ p ?_,by simp [unit],?_⟩
  · intro j ne rng
    simp [ne,show j ≠ 19 by omega]
  simp [unit,size,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]

theorem flatDividingSubwalls_aux_trial.disjoint (s : flatDividingSubwalls_aux_stable P)
    {X Y : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (a : flatDividingSubwalls_aux_maskKey P t X) (b : flatDividingSubwalls_aux_maskKey P t Y) :
    flatDividingSubwalls_aux_trial r P (fun i ↦ Disjoint (X i) (Y i)) := by
  apply (flatDividingSubwalls_aux_trial.every s (flatDividingSubwalls_aux_pred.and a b).neg).congr
  intro i
  exact ⟨fun h ↦ Set.disjoint_left.mpr fun j hx hy ↦ h j ⟨hx,hy⟩,
    fun h j e ↦ Set.disjoint_left.mp h e.1 e.2⟩

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}
    {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_key.base (g : Ω → flatDividingSubwalls_aux_inp r)
    (heap : ∀ z w, Q z w → flatDividingSubwalls_aux_heap (g z) w) :
    flatDividingSubwalls_aux_key Q (fun z ↦ flatDividingSubwalls_aux_origin (g z)) := by
  apply (flatDividingSubwalls_aux_key.const 15).peek
  intro z w p
  have h := heap z w p
  have := h.big
  exact ⟨by omega,by decide,by decide,by decide,h.loaded.base⟩

private theorem flatDividingSubwalls_aux_key.field (g : Ω → flatDividingSubwalls_aux_inp r)
    (heap : ∀ z w, Q z w → flatDividingSubwalls_aux_heap (g z) w)
    (t : flatDividingSubwalls_aux_port) (b : Bool) (real : t ≠ .steps ∨ b = false)
    (v : ∀ z, Fin (t.len (g z))) (key : flatDividingSubwalls_aux_key Q (fun z ↦ (v z).val)) :
    flatDividingSubwalls_aux_key Q (fun z ↦ if b then (t.row (g z) (v z).val).2 else (t.row (g z) (v z).val).1) := by
  have base : flatDividingSubwalls_aux_key Q (fun z ↦ t.addr (g z)) := by
    apply (flatDividingSubwalls_aux_key.const t.baseReg).peek
    intro z w p
    have h := heap z w p
    have := h.big
    have le : t.baseReg ≤ 11 := by cases t <;> decide
    exact ⟨by omega,by omega,by omega,by omega,h.loaded.addr _⟩
  apply (base.add (((flatDividingSubwalls_aux_key.const t.stride).mul key).add (flatDividingSubwalls_aux_key.const (flatDividingSubwalls_aux_offset t b)))).peek
  intro z w p
  have h := heap z w p
  have off : flatDividingSubwalls_aux_offset t b < t.stride := by cases t <;> cases b <;> decide
  have row := Nat.mul_le_mul_left t.stride (v z).isLt
  rw [Nat.mul_succ] at row
  obtain ⟨lo,hi⟩ := t.scope (g z)
  rw [t.size,flatDividingSubwalls_aux_memSize] at hi
  have gap := h.gap
  have short := flatDividingSubwalls_aux_numSteps (g z)
  unfold flatDividingSubwalls_aux_origin at gap
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  simpa only [ite_eq_left (v z).isLt] using flatDividingSubwalls_aux_field h.loaded t b (v z).val real

theorem flatDividingSubwalls_aux_stable.tail (s : flatDividingSubwalls_aux_stable P) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .edges) (fun z ↦ (z.1.G.tail z.2).val) := by
  have h := flatDividingSubwalls_aux_key.field (Q := flatDividingSubwalls_aux_rowAt P .edges) Sigma.fst (fun _ _ p ↦ s.heap _ _ p.1)
    .edges false (.inr rfl) Sigma.snd (s.row .edges)
  apply h.congr
  rintro ⟨i,j⟩
  have lt : j.val < i.m := j.isLt
  simp [flatDividingSubwalls_aux_port.row,lt]
  rfl

theorem flatDividingSubwalls_aux_stable.head (s : flatDividingSubwalls_aux_stable P) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .edges) (fun z ↦ (z.1.G.head z.2).val) := by
  have h := flatDividingSubwalls_aux_key.field (Q := flatDividingSubwalls_aux_rowAt P .edges) Sigma.fst (fun _ _ p ↦ s.heap _ _ p.1)
    .edges true (.inl (by intro e; cases e)) Sigma.snd (s.row .edges)
  apply h.congr
  rintro ⟨i,j⟩
  have lt : j.val < i.m := j.isLt
  simp [flatDividingSubwalls_aux_port.row,lt]
  rfl

private theorem flatDividingSubwalls_aux_stable.step (s : flatDividingSubwalls_aux_stable P) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .steps) (fun z ↦ ((flatDividingSubwalls_aux_stepList z.1).get z.2).val) := by
  have h := flatDividingSubwalls_aux_key.field (Q := flatDividingSubwalls_aux_rowAt P .steps) Sigma.fst (fun _ _ p ↦ s.heap _ _ p.1)
    .steps false (.inr rfl) Sigma.snd (s.row .steps)
  apply h.congr
  rintro ⟨i,j⟩
  have lt : j.val < (flatDividingSubwalls_aux_stepList i).length := j.isLt
  simp [flatDividingSubwalls_aux_port.row,lt]
  rfl

theorem flatDividingSubwalls_aux_stable.coord (s : flatDividingSubwalls_aux_stable P) (b : Bool) :
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦
      if b then (flatDividingSubwalls_aux_coords z.1 z.2).2 else (flatDividingSubwalls_aux_coords z.1 z.2).1) := by
  have h := flatDividingSubwalls_aux_key.field (Q := flatDividingSubwalls_aux_rowAt P .vertices) Sigma.fst (fun _ _ p ↦ s.heap _ _ p.1)
    .vertices b (.inl (by intro e; cases e)) Sigma.snd (s.row .vertices)
  apply h.congr
  rintro ⟨i,j⟩
  have lt : j.val < i.u := j.isLt
  simp [flatDividingSubwalls_aux_port.row,lt]
  rfl

-- Slots above the input have a common stride. Each slot can hold
-- one vertex column, one edge column or one column of wall steps.
def flatDividingSubwalls_aux_slot (c : ℕ) (i : flatDividingSubwalls_aux_inp r) := (c+1)*flatDividingSubwalls_aux_origin i

theorem flatDividingSubwalls_aux_slot.low (c : ℕ) (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_origin i ≤ flatDividingSubwalls_aux_slot c i := by
  rw [flatDividingSubwalls_aux_slot,Nat.succ_mul]
  omega

theorem flatDividingSubwalls_aux_slot.next (c : ℕ) (i : flatDividingSubwalls_aux_inp r) :
    flatDividingSubwalls_aux_slot (c+1) i = flatDividingSubwalls_aux_slot c i + flatDividingSubwalls_aux_origin i := Nat.succ_mul _ _

theorem flatDividingSubwalls_aux_slot.big (c : ℕ) (i : flatDividingSubwalls_aux_inp r) : 38 < flatDividingSubwalls_aux_slot c i :=
  lt_of_lt_of_le (by unfold flatDividingSubwalls_aux_origin; omega) (flatDividingSubwalls_aux_slot.low c i)

theorem flatDividingSubwalls_aux_slot.ends (c : ℕ) (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) :
    flatDividingSubwalls_aux_slot c i + t.len i < flatDividingSubwalls_aux_slot (c+1) i := by
  rw [flatDividingSubwalls_aux_slot.next]
  have := t.shorter i
  unfold flatDividingSubwalls_aux_origin
  omega

theorem flatDividingSubwalls_aux_key.slot (c : ℕ) (g : Ω → flatDividingSubwalls_aux_inp r)
    (heap : ∀ z w, Q z w → flatDividingSubwalls_aux_heap (g z) w) :
    flatDividingSubwalls_aux_key Q (fun z ↦ flatDividingSubwalls_aux_slot c (g z)) :=
  (flatDividingSubwalls_aux_key.const (c+1)).mul (flatDividingSubwalls_aux_key.base g heap)

def flatDividingSubwalls_aux_column (c : ℕ) (t : flatDividingSubwalls_aux_port) (v : flatDividingSubwalls_aux_rowIndex r t → ℕ)
    (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) := ∀ j : Fin (t.len i), w (flatDividingSubwalls_aux_slot c i+j.val) = v ⟨i,j⟩

theorem flatDividingSubwalls_aux_column.read {c : ℕ} {v : flatDividingSubwalls_aux_rowIndex r t → ℕ}
    (g : Ω → flatDividingSubwalls_aux_inp r)
    (heap : ∀ z w, Q z w → flatDividingSubwalls_aux_heap (g z) w)
    (room : ∀ z w, Q z w → flatDividingSubwalls_aux_slot (c+1) (g z) ≤ w 38)
    (data : ∀ z w, Q z w → flatDividingSubwalls_aux_column c t v (g z) w)
    (j : ∀ z, Fin (t.len (g z))) (key : flatDividingSubwalls_aux_key Q (fun z ↦ (j z).val)) :
    flatDividingSubwalls_aux_key Q (fun z ↦ v ⟨g z,j z⟩) := by
  apply ((flatDividingSubwalls_aux_key.slot c g heap).add key).peek
  intro z w p
  have lo := flatDividingSubwalls_aux_slot.big c (g z)
  have len := (j z).isLt
  have end' := (flatDividingSubwalls_aux_slot.ends c (g z) t).trans_le (room z w p)
  exact ⟨by omega,by omega,by omega,by omega,data z w p (j z)⟩

theorem flatDividingSubwalls_aux_pass.fill (s : flatDividingSubwalls_aux_stable P) (c : ℕ) {v : flatDividingSubwalls_aux_rowIndex r t → ℕ}
    (key : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) v)
    (room : ∀ i w, P i w → flatDividingSubwalls_aux_slot (c+1) i ≤ w 38)
    (small : ∀ z w, flatDividingSubwalls_aux_rowAt P t z w → v z ≤ w 38)
    (write : ∀ z w, flatDividingSubwalls_aux_rowAt P t z w →
      P z.1 (update w (flatDividingSubwalls_aux_slot c z.1+z.2.val) (v z))) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_column c t v i w) := by
  let J (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (w : flatDividingSubwalls_aux_mem) := P i w ∧
    ∀ j : Fin (t.len i), j.val < k → w (flatDividingSubwalls_aux_slot c i+j.val) = v ⟨i,j⟩
  have sub (z : flatDividingSubwalls_aux_rowIndex r t) (w) (h : flatDividingSubwalls_aux_scanAt J t z w) :
      flatDividingSubwalls_aux_rowAt P t z w := ⟨h.1.1,h.2⟩
  have base := flatDividingSubwalls_aux_key.slot c (Q := flatDividingSubwalls_aux_rowAt P t) Sigma.fst fun _ _ p ↦ s.heap _ _ p.1
  apply flatDividingSubwalls_aux_pass.scan t J _ _ ((base.add (s.row t)).pull id sub) (key.pull id sub)
  · intro i w p
    refine ⟨s.keep i w _ p ?_,fun j h ↦ by omega⟩
    intro j _ rng
    simp [show j ≠ 20 by omega,show j ≠ 21 by omega]
  · exact fun _ _ _ p ↦ s.heap _ _ p.1
  · intro z w p
    have lo := flatDividingSubwalls_aux_slot.big c z.1
    have last := (flatDividingSubwalls_aux_slot.ends c z.1 t).trans_le (room _ _ p.1.1)
    have lt := z.2.isLt
    dsimp only [id]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,small z w (sub z w p)⟩
  · intro z w p
    have lo := flatDividingSubwalls_aux_slot.big c z.1
    dsimp only [id]
    refine ⟨s.keep _ _ _ (write z w (sub z w p)) ?_,?_⟩
    · intro j _ rng
      simp [flatDividingSubwalls_aux_tick,Function.update_apply,show j ≠ 19 by omega,show j ≠ 21 by omega]
    intro j lt
    have hi : 21 < flatDividingSubwalls_aux_slot c z.1+j.val := by omega
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with e|e
    · rw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact p.1.2 j e
    rw [Fin.ext e,flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega),Function.update_self]
  exact fun _ _ p ↦ ⟨p.1,fun j ↦ p.2 j j.isLt⟩

end

section

variable {c d : ℕ} {t : flatDividingSubwalls_aux_port} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- Preserve the input registers and all completed columns below c.
-- The remaining slots below d can be used for a single trial.
def flatDividingSubwalls_aux_permanent (c : ℕ) (i : flatDividingSubwalls_aux_inp r) (j : ℕ) :=
  (1 ≤ j ∧ j ≤ 15 ∧ j ≠ 3) ∨ (38 < j ∧ j < flatDividingSubwalls_aux_slot c i)

structure flatDividingSubwalls_aux_limits (d : ℕ) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) : Prop where
  room : flatDividingSubwalls_aux_slot d i ≤ w 38
  spare : ∀ j, w 38 ≤ j → w j = 0
  bound : ∀ j, j ≠ 3 → (j < 19 ∨ 21 < j) → w j ≤ w 38

structure flatDividingSubwalls_aux_archive (c d : ℕ) (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) : Prop where
  base : ∀ i w, P i w → flatDividingSubwalls_aux_loaded i w
  size : ∀ i w, P i w → flatDividingSubwalls_aux_limits d i w
  retain : ∀ i w z, P i w → flatDividingSubwalls_aux_limits d i z →
    (∀ j, flatDividingSubwalls_aux_permanent c i j → z j = w j) → P i z

theorem flatDividingSubwalls_aux_slot.mono (h : c ≤ d) (i : flatDividingSubwalls_aux_inp r) :
    flatDividingSubwalls_aux_slot c i ≤ flatDividingSubwalls_aux_slot d i := Nat.mul_le_mul_right _ (Nat.succ_le_succ h)

private theorem flatDividingSubwalls_aux_permanent.mono {i : flatDividingSubwalls_aux_inp r} {j : ℕ} (h : flatDividingSubwalls_aux_permanent c i j)
    {b : ℕ} (le : c ≤ b) : flatDividingSubwalls_aux_permanent b i j :=
  h.imp_right fun e ↦ ⟨e.1,e.2.trans_le (flatDividingSubwalls_aux_slot.mono le i)⟩

theorem flatDividingSubwalls_aux_limits.big {i : flatDividingSubwalls_aux_inp r} {w} (h : flatDividingSubwalls_aux_limits d i w) :
    38 < w 38 := (flatDividingSubwalls_aux_slot.big d i).trans_le h.room

private theorem flatDividingSubwalls_aux_limits.tmp {i : flatDividingSubwalls_aux_inp r} {w z : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_limits d i w)
    (eq : ∀ j, j ≠ 3 → (j < 19 ∨ 21 < j) → z j = w j) : flatDividingSubwalls_aux_limits d i z := by
  have a := h.big
  have e : z 38 = w 38 := eq _ (by decide) (.inr (by decide))
  refine ⟨by rw [e]; exact h.room,?_,?_⟩
  · intro j lt
    rw [eq j (by omega) (.inr (by omega))]
    exact h.spare j (by omega)
  intro j ne rng
  rw [e,eq j ne rng]
  exact h.bound j ne rng

theorem flatDividingSubwalls_aux_limits.set {i : flatDividingSubwalls_aux_inp r} {w : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_limits d i w)
    {j v : ℕ} (ne : j ≠ 38) (lt : j < w 38) (le : v ≤ w 38) :
    flatDividingSubwalls_aux_limits d i (update w j v) := by
  have e : update w j v 38 = w 38 := Function.update_of_ne ne.symm _ _
  refine ⟨by rw [e]; exact h.room,?_,?_⟩
  · intro k hk
    rw [e] at hk
    rw [Function.update_of_ne (show k ≠ j by omega)]
    exact h.spare k hk
  intro k ex rng
  rw [e]
  by_cases eq : k = j
  · rwa [eq,Function.update_self]
  rw [Function.update_of_ne eq]
  exact h.bound _ ex rng

theorem flatDividingSubwalls_aux_archive.stable (a : flatDividingSubwalls_aux_archive c d P) : flatDividingSubwalls_aux_stable P := by
  refine ⟨fun i w p ↦ ⟨a.base i w p,(flatDividingSubwalls_aux_slot.low d i).trans (a.size i w p).room,
    (a.size i w p).spare⟩,?_⟩
  intro i w z p eq
  apply a.retain i w z p ((a.size i w p).tmp eq)
  intro j hj
  unfold flatDividingSubwalls_aux_permanent at hj
  exact eq j (by omega) (by omega)

def flatDividingSubwalls_aux_withColumn (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (c : ℕ) (t : flatDividingSubwalls_aux_port)
    (v : flatDividingSubwalls_aux_rowIndex r t → ℕ) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) :=
  P i w ∧ flatDividingSubwalls_aux_column c t v i w

theorem flatDividingSubwalls_aux_archive.append (a : flatDividingSubwalls_aux_archive c d P) (t : flatDividingSubwalls_aux_port)
    (v : flatDividingSubwalls_aux_rowIndex r t → ℕ) : flatDividingSubwalls_aux_archive (c+1) d (flatDividingSubwalls_aux_withColumn P c t v) := by
  refine ⟨fun _ _ p ↦ a.base _ _ p.1,fun _ _ p ↦ a.size _ _ p.1,?_⟩
  intro i w z p hz eq
  refine ⟨a.retain _ _ _ p.1 hz (fun _ j ↦ eq _ (j.mono (Nat.le_succ c))),?_⟩
  intro j
  have end' := flatDividingSubwalls_aux_slot.ends c i t
  have lo := flatDividingSubwalls_aux_slot.big c i
  rw [eq _ (.inr ⟨by omega,by omega⟩)]
  exact p.2 j

theorem flatDividingSubwalls_aux_archive.fill (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    {v : flatDividingSubwalls_aux_rowIndex r t → ℕ} (key : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) v)
    (small : ∀ z, v z ≤ flatDividingSubwalls_aux_origin z.1) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_withColumn P c t v) := by
  have room (i w) (p : P i w) := (flatDividingSubwalls_aux_slot.mono gap i).trans (a.size i w p).room
  have le (z : flatDividingSubwalls_aux_rowIndex r t) (w) (p : flatDividingSubwalls_aux_rowAt P t z w) :=
    (small z).trans (a.stable.heap _ _ p.1).gap
  apply flatDividingSubwalls_aux_pass.fill a.stable c key room le
  intro z w p
  have lo := flatDividingSubwalls_aux_slot.big c z.1
  have end' := (flatDividingSubwalls_aux_slot.ends c z.1 t).trans_le (room _ _ p.1)
  have lt := z.2.isLt
  apply a.retain _ _ _ p.1 ((a.size _ _ p.1).set (by omega) (by omega) (le _ _ p))
  intro j hj
  unfold flatDividingSubwalls_aux_permanent at hj
  exact Function.update_of_ne (by omega) _ _

theorem flatDividingSubwalls_aux_archive.reg (a : flatDividingSubwalls_aux_archive c d P) {i w} (p : P i w) {j v : ℕ}
    (tmp : j = 0 ∨ 16 ≤ j ∧ j < 38) (le : v ≤ w 38) :
    P i (update w j v) := by
  have h := a.size i w p
  have := h.big
  apply a.retain i w _ p (h.set (by omega) (by omega) le)
  intro k hk
  unfold flatDividingSubwalls_aux_permanent at hk
  exact Function.update_of_ne (by omega) _ _

end

section

variable {P R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

theorem flatDividingSubwalls_aux_stable.extra (s : flatDividingSubwalls_aux_stable P)
    (keep : ∀ i w z, P i w → R i w →
      (∀ j, j ≠ 3 → (j < 19 ∨ 21 < j) → z j = w j) → R i z) :
    flatDividingSubwalls_aux_stable (fun i w ↦ P i w ∧ R i w) :=
  ⟨fun _ _ p ↦ s.heap _ _ p.1,fun i w z p e ↦ ⟨s.keep i w z p.1 e,keep i w z p.1 p.2 e⟩⟩

theorem flatDividingSubwalls_aux_maskKey.restrict {t : flatDividingSubwalls_aux_port} {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))}
    (a : flatDividingSubwalls_aux_maskKey P t X) (sub : ∀ i m, R i m → P i m) : flatDividingSubwalls_aux_maskKey R t X :=
  flatDividingSubwalls_aux_pred.pull a id fun _ _ p ↦ ⟨sub _ _ p.1,p.2⟩

-- Scan the vertex list for a specified original vertex. A later row
-- cannot overwrite its label since the identification is injective.
private theorem flatDividingSubwalls_aux_pass.findVertex (s : flatDividingSubwalls_aux_stable P) (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u)
    (eq : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {x i})) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ w 3 = (x i).val) := by
  let F (i : flatDividingSubwalls_aux_inp r) (k : ℕ) := if (x i).val < k then (x i).val else 0
  have step : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) .vertices) (fun z ↦ F z.1 (z.2.val+1)) := by
    have same : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_scanAt (flatDividingSubwalls_aux_upto P F) .vertices)
        (fun z ↦ z.2 = x z.1) := flatDividingSubwalls_aux_key.inFold eq F
    apply (same.choose ((s.row .vertices).inFold F) (flatDividingSubwalls_aux_key.foldRead s .vertices F)).congr
    rintro ⟨i,j⟩
    dsimp only [F]
    by_cases h : j = x i
    · rw [ite_eq_left h,h,ite_eq_left (Nat.lt_succ_self _)]
    have ne : j.val ≠ (x i).val := mt Fin.ext h
    rw [ite_eq_right h]
    split <;> split <;> omega
  have small (i k) (_ : k ≤ flatDividingSubwalls_aux_port.vertices.len i) : F i k ≤ flatDividingSubwalls_aux_origin i := by
    have := (x i).isLt
    unfold F flatDividingSubwalls_aux_origin
    split <;> omega
  have h := flatDividingSubwalls_aux_pass.fold s .vertices F (by simp [F]) small step
  unfold flatDividingSubwalls_aux_upto at h
  simpa only [F,flatDividingSubwalls_aux_port.len,ite_eq_left (Fin.isLt _)] using h

private theorem flatDividingSubwalls_aux_pass.findReg (s : flatDividingSubwalls_aux_stable P) (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin i.u)
    (eq : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {x i})) (b : ℕ)
    (set : ∀ i w, P i w → P i (update w b (x i).val)) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ w b = (x i).val) := by
  apply (flatDividingSubwalls_aux_pass.findVertex s x eq).seq
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_fast.plus b 3 14)
  rintro i w ⟨p,found⟩
  simpa only [found,(s.heap i w p).loaded.zero,add_zero,Function.update_self,and_true] using
    set i w p

private theorem flatDividingSubwalls_aux_archive.corners (a : flatDividingSubwalls_aux_archive c d P)
    (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin 4 → Fin i.u)
    (key : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {x i j})) :
    flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ flatDividingSubwalls_aux_terminals w (x i)) := by
  have save (i w) (p : P i w) (j) (b) (hb : b = 0 ∨ 16 ≤ b ∧ b < 38) :
      P i (update w b (x i j).val) := by
    apply a.reg p hb
    have lo := (a.stable.heap i w p).gap
    have lt := (x i j).isLt
    unfold flatDividingSubwalls_aux_origin at lo
    omega
  have reg {R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} (s : flatDividingSubwalls_aux_stable R) (b : ℕ)
      (hb : b = 0 ∨ 16 ≤ b ∧ b ≤ 18) (j : Fin 4) :
      flatDividingSubwalls_aux_stable (fun i w ↦ R i w ∧ w b = (x i j).val) := by
    apply s.extra (R := fun i w ↦ w b = (x i j).val)
    intro i w z _ e same
    exact (same _ (by omega) (by omega)).trans e
  have first := flatDividingSubwalls_aux_pass.findReg a.stable (fun i ↦ x i 0) (key 0) 0
    (fun i w p ↦ save i w p 0 0 (by decide))
  have s₀ := reg a.stable 0 (by decide) 0
  have second := flatDividingSubwalls_aux_pass.findReg s₀ (fun i ↦ x i 1)
    ((key 1).restrict (fun _ _ p ↦ p.1)) 16 (fun i w p ↦
      ⟨save i w p.1 1 16 (by decide),by simpa using p.2⟩)
  have s₁ := reg s₀ 16 (by decide) 1
  have third := flatDividingSubwalls_aux_pass.findReg s₁ (fun i ↦ x i 2)
    ((key 2).restrict (fun _ _ p ↦ p.1.1)) 17 (fun i w p ↦
      ⟨⟨save i w p.1.1 2 17 (by decide),by simpa using p.1.2⟩,by simpa using p.2⟩)
  have s₂ := reg s₁ 17 (by decide) 2
  have fourth := flatDividingSubwalls_aux_pass.findReg s₂ (fun i ↦ x i 3)
    ((key 3).restrict (fun _ _ p ↦ p.1.1.1)) 18 (fun i w p ↦
      ⟨⟨⟨save i w p.1.1.1 3 18 (by decide),by simpa using p.1.1.2⟩,
        by simpa using p.1.2⟩,by simpa using p.2⟩)
  simpa only [flatDividingSubwalls_aux_terminals,and_assoc] using ((first.seq second).seq third).seq fourth

end

section

variable {c d : ℕ} {i : flatDividingSubwalls_aux_inp r} {w : flatDividingSubwalls_aux_mem}

private theorem flatDividingSubwalls_aux_loaded.preserve {z : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_loaded i w)
    (eq : ∀ j, flatDividingSubwalls_aux_permanent c i j → z j = w j) : flatDividingSubwalls_aux_loaded i z := by
  have low (j : ℕ) (hj : 1 ≤ j) (le : j ≤ 15) (ne : j ≠ 3) :=
    eq j (.inl ⟨hj,le,ne⟩)
  refine ⟨(low _ (by decide) (by decide) (by decide)).trans h.unit,
    (low _ (by decide) (by decide) (by decide)).trans h.zero,
    (low _ (by decide) (by decide) (by decide)).trans h.base,
    by rw [low 1 (by decide) (by decide) (by decide)]; exact h.cursor,?_,?_,?_,?_⟩
  · intro t
    exact (low _ (by cases t <;> decide) (by cases t <;> decide)
      (by cases t <;> decide)).trans (h.size t)
  · intro t
    exact (low _ (by cases t <;> decide) (by cases t <;> decide)
      (by cases t <;> decide)).trans (h.addr t)
  · intro t
    exact (low _ (by cases t <;> decide) (by cases t <;> decide)
      (by cases t <;> decide)).trans (h.stride t)
  intro t j
  obtain ⟨a,b⟩ := t.scope i
  have := flatDividingSubwalls_aux_numSteps i
  have lim := flatDividingSubwalls_aux_slot.low c i
  rw [flatDividingSubwalls_aux_memSize] at b
  unfold flatDividingSubwalls_aux_origin at lim
  exact (eq _ (.inr ⟨by omega,by omega⟩)).trans (h.cells t j)

-- The edge flags, outside vertices and seed occupy consecutive slots.
-- The society starts at the old stack pointer, above all three slots.
private def flatDividingSubwalls_aux_wire (c : ℕ) (w : flatDividingSubwalls_aux_mem) :=
  let x := (c+1)*w 2*w 15
  let m := update (update (update w 3 0) 20 0) 21 0
  let m := update (update (update m 27 x) 35 (x+w 15)) 26 (x+w 15+w 15)
  update (update m 19 (w 38)) 37 (w 38+w 2)

private theorem flatDividingSubwalls_aux_wireFast (c : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_wire c) := by
  open flatDividingSubwalls_aux_fast in
    have a := ((minus 3 2 2).comp (minus 20 2 2)).comp (minus 21 2 2)
    have b := (a.comp (literal 27 (c+1) (by decide))).comp (times 27 27 15)
    have e := (b.comp (plus 35 27 15)).comp (plus 26 35 15)
    unfold flatDividingSubwalls_aux_wire
    simpa using (e.comp (plus 19 38 3)).comp (plus 37 19 2)

private theorem flatDividingSubwalls_aux_wireKeep (c : ℕ) (w : flatDividingSubwalls_aux_mem) (j : ℕ)
    (hj : (j < 19 ∧ j ≠ 3) ∨ 38 ≤ j) : flatDividingSubwalls_aux_wire c w j = w j := by
  simp [flatDividingSubwalls_aux_wire,show j ≠ 3 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega,
    show j ≠ 21 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,
    show j ≠ 35 by omega,show j ≠ 37 by omega]

private theorem flatDividingSubwalls_aux_wireBound (base : flatDividingSubwalls_aux_loaded i w) (size : flatDividingSubwalls_aux_limits d i w)
    (gap : c+3 ≤ d) : flatDividingSubwalls_aux_bound ((w 38+1)^2) (flatDividingSubwalls_aux_wire c w) := by
  have a := (flatDividingSubwalls_aux_slot.mono gap i).trans size.room
  simp only [flatDividingSubwalls_aux_slot.next] at a
  unfold flatDividingSubwalls_aux_slot at a
  have up : w 38+1 ≤ (w 38+1)^2 := Nat.le_self_pow (by decide) _
  have u := base.unit
  have b := base.base
  intro j
  apply le_trans _ up
  by_cases tmp : j = 3 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 26 ∨ j = 27 ∨ j = 35 ∨ j = 37
  · rcases tmp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [flatDividingSubwalls_aux_wire,u,b] <;> omega
  have le := size.bound j (by omega) (by omega)
  simp [flatDividingSubwalls_aux_wire,show j ≠ 3 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega,
    show j ≠ 21 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,
    show j ≠ 35 by omega,show j ≠ 37 by omega]
  omega

private theorem flatDividingSubwalls_aux_wireSpec {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d) (p : P i w)
    (W : Wall i.G (h+1)) (A : Set (Fin i.m)) (x : Fin 4 → Fin i.u)
    (corners : W.corners x) (args : flatDividingSubwalls_aux_terminals w x)
    (flags : ∀ e : Fin i.m, w (flatDividingSubwalls_aux_slot c i+e.val) = flatDividingSubwalls_aux_flag (e ∈ A))
    (mask : ∀ v : Fin i.u, w (flatDividingSubwalls_aux_slot (c+1) i+v.val) = flatDividingSubwalls_aux_flag (v ∈ i.H.vertices \ W.vertices))
    (seed : ∀ v : Fin i.u, w (flatDividingSubwalls_aux_slot (c+2) i+v.val) = flatDividingSubwalls_aux_stateOf W.rimᶜ (W.vertices \ W.rim) v) :
    flatDividingSubwalls_aux_siteReady (i := i) (P i) W A (flatDividingSubwalls_aux_wire c w) := by
  let M := flatDividingSubwalls_aux_wire c w
  have base := a.base i w p
  have lim := a.size i w p
  have room := (flatDividingSubwalls_aux_slot.mono gap i).trans lim.room
  have low := flatDividingSubwalls_aux_slot.low c i
  have big := flatDividingSubwalls_aux_slot.big c i
  have slots : flatDividingSubwalls_aux_slot c i + i.m ≤ flatDividingSubwalls_aux_slot (c+2) i ∧
      flatDividingSubwalls_aux_slot (c+1) i + i.u ≤ flatDividingSubwalls_aux_slot (c+2) i ∧
      flatDividingSubwalls_aux_slot (c+2) i + i.u ≤ w 38 := by
    simp only [flatDividingSubwalls_aux_slot.next] at room ⊢
    unfold flatDividingSubwalls_aux_origin at room ⊢
    omega
  have e : M 27 = flatDividingSubwalls_aux_slot c i := by simp [M,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have y : M 35 = flatDividingSubwalls_aux_slot (c+1) i := by
    rw [flatDividingSubwalls_aux_slot.next]
    simp [M,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have s : M 26 = flatDividingSubwalls_aux_slot (c+2) i := by
    rw [flatDividingSubwalls_aux_slot.next,flatDividingSubwalls_aux_slot.next]
    simp [M,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have top : M 19 = w 38 := by simp [M,flatDividingSubwalls_aux_wire]
  have bit : M 37 = w 38 + 1 := by simp [M,flatDividingSubwalls_aux_wire,base.unit]
  have load : flatDividingSubwalls_aux_loaded i M := by
    apply base.preserve (c := c)
    intro j hj
    unfold flatDividingSubwalls_aux_permanent at hj
    exact flatDividingSubwalls_aux_wireKeep _ _ _ (by omega)
  have floor : 50+10*(i.u+i.m) ≤ w 38 := (flatDividingSubwalls_aux_slot.low d i).trans lim.room
  have bound : w 38+(5*i.m+17) ≤ (w 38+1)^2 := by nlinarith
  refine ⟨⟨x,corners,?_⟩,?_⟩
  · change flatDividingSubwalls_aux_readyWall _ _ _ _ ((M 37)^2) M
    rw [bit]
    refine ⟨load.network (by omega) (by omega) ?_ (by omega),
      flatDividingSubwalls_aux_wireBound base lim gap,load.zero,⟨fun _ h ↦ h.2,fun _ _ _ ↦ rfl,?_⟩,
      ⟨?_,by omega,?_⟩,?_,by omega,by omega,by omega,?_⟩
    · intro j
      rw [e]
      exact (flatDividingSubwalls_aux_wireKeep c w _ (.inr (by omega))).trans (flags j)
    · intro j
      rw [s]
      have := flatDividingSubwalls_aux_slot.big (c+2) i
      exact (flatDividingSubwalls_aux_wireKeep c w _ (.inr (by omega))).trans (seed j)
    · have := flatDividingSubwalls_aux_slot.big (c+1) i
      omega
    · intro j
      rw [y]
      have := flatDividingSubwalls_aux_slot.big (c+1) i
      exact (flatDividingSubwalls_aux_wireKeep c w _ (.inr (by omega))).trans (mask j)
    · simpa [M,flatDividingSubwalls_aux_terminals,flatDividingSubwalls_aux_wire] using args
    intro j hj
    exact (flatDividingSubwalls_aux_wireKeep c w _ (.inr (by omega))).trans (lim.spare j (by omega))
  rintro z ⟨⟨small,free⟩,high,keep⟩
  change M 19 < z 38 at high
  apply a.retain _ w _ p ⟨by have := lim.room; omega,free,fun j ne _ ↦ small j ne⟩
  intro j hj
  unfold flatDividingSubwalls_aux_permanent at hj
  have gone : flatDividingSubwalls_aux_slot c i ≤ M 26 := by omega
  exact (keep j (by change j < 19 ∨ 38 < j ∧ j < M 26; omega) (by omega)).trans
    (flatDividingSubwalls_aux_wireKeep c w j (by omega))

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_flag.small (i : flatDividingSubwalls_aux_inp r) (p : Prop) : flatDividingSubwalls_aux_flag p ≤ flatDividingSubwalls_aux_origin i := by
  unfold flatDividingSubwalls_aux_flag flatDividingSubwalls_aux_origin
  split <;> omega

-- Graph Minors XIII (9.1), (9.7). Stage a compass without disturbing
-- the permanent columns needed for the other translates.
theorem flatDividingSubwalls_aux_archive.equip (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin 4 → Fin i.u)
    (corners : ∀ i, (W i).corners (x i))
    (labels : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {x i j}))
    (edges : flatDividingSubwalls_aux_maskKey P .edges A)
    (host : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    (live : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).vertices))
    (rim : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).rim)) :
    flatDividingSubwalls_aux_schedule r P (fun i M ↦ (∃ w, P i w ∧ M 19 = w 38) ∧
      flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i) M) := by
  let flags (z : flatDividingSubwalls_aux_rowIndex r .edges) := flatDividingSubwalls_aux_flag (z.2 ∈ A z.1)
  let outside (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
    flatDividingSubwalls_aux_flag (z.2 ∈ z.1.H.vertices \ (W z.1).vertices)
  let seed (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
    flatDividingSubwalls_aux_stateOf (W z.1).rimᶜ ((W z.1).vertices \ (W z.1).rim) z.2
  have f : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .edges) flags := edges
  have y : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) outside :=
    flatDividingSubwalls_aux_pred.and host (flatDividingSubwalls_aux_pred.neg live)
  have s : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) seed := by
    have off := flatDividingSubwalls_aux_pred.neg rim
    apply ((flatDividingSubwalls_aux_pred.and live off).choose (flatDividingSubwalls_aux_key.const 2)
      (off.choose (flatDividingSubwalls_aux_key.const 1) (flatDividingSubwalls_aux_key.const 0))).congr
    intro z
    rfl
  have first := a.fill (by omega) f (fun z ↦ flatDividingSubwalls_aux_flag.small z.1 _)
  have a₁ := a.append .edges flags
  have second := a₁.fill (by omega) (v := outside)
    (y.pull id (fun _ _ p ↦ ⟨p.1.1,p.2⟩)) (fun z ↦ flatDividingSubwalls_aux_flag.small z.1 _)
  have a₂ := a₁.append .vertices outside
  have third := a₂.fill (by omega) (v := seed)
    (s.pull id (fun _ _ p ↦ ⟨p.1.1.1,p.2⟩)) (by
      intro z
      unfold seed flatDividingSubwalls_aux_stateOf flatDividingSubwalls_aux_origin
      split_ifs <;> omega)
  have a₃ := a₂.append .vertices seed
  have last := a₃.corners x (fun j ↦ (labels j).restrict (fun _ _ p ↦ p.1.1.1))
  apply flatDividingSubwalls_aux_pass.schedule
  apply (((first.seq second).seq third).seq last).seq
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_wireFast c)
  rintro i w ⟨⟨⟨⟨p,edge⟩,mask⟩,state⟩,term⟩
  refine ⟨⟨w,p,by simp [flatDividingSubwalls_aux_wire]⟩,?_⟩
  exact flatDividingSubwalls_aux_wireSpec a gap p (W i) (A i) (x i) (corners i) term edge mask state

theorem flatDividingSubwalls_aux_archive.setup (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (W : ∀ i : flatDividingSubwalls_aux_inp r, Wall i.G (h+1)) (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m))
    (x : ∀ i : flatDividingSubwalls_aux_inp r, Fin 4 → Fin i.u)
    (corners : ∀ i, (W i).corners (x i))
    (labels : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ {x i j}))
    (edges : flatDividingSubwalls_aux_maskKey P .edges A)
    (host : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices))
    (live : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).vertices))
    (rim : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i).rim)) :
    flatDividingSubwalls_aux_schedule r P (fun i ↦ flatDividingSubwalls_aux_siteReady (i := i) (P i) (W i) (A i)) := by
  exact (a.equip gap W A x corners labels edges host live rim).weaken fun _ _ q ↦ q.2

end

section

def flatDividingSubwalls_aux_initialTables (c d : ℕ) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_ready c i w ∧ flatDividingSubwalls_aux_limits d i w

theorem flatDividingSubwalls_aux_initialTables.archive (c d : ℕ) :
    flatDividingSubwalls_aux_archive 0 d (flatDividingSubwalls_aux_initialTables (r := r) c d) := by
  refine ⟨fun _ _ a ↦ a.1.1,fun _ _ a ↦ a.2,?_⟩
  rintro i w z ⟨⟨base,pos,apart⟩,_⟩ lim eq
  have same : z 1 = w 1 := eq 1 (.inl (by decide))
  exact ⟨⟨base.preserve eq,same.trans pos,apart.trans_eq same.symm⟩,lim⟩

private def flatDividingSubwalls_aux_startTables (d : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  update (update m 38 ((d+1)*m 2*m 15)) 21 0

private theorem flatDividingSubwalls_aux_startTables.fast (d : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_startTables d) := by
  unfold flatDividingSubwalls_aux_startTables
  simpa using (((flatDividingSubwalls_aux_fast.literal 38 (d+1) (by decide)).comp
    (flatDividingSubwalls_aux_fast.times 38 38 15)).comp (flatDividingSubwalls_aux_fast.minus 21 2 2))

private def flatDividingSubwalls_aux_raise (w : flatDividingSubwalls_aux_mem) :=
  update (update (update w 19 (w (w 21))) 38 (max (w 38) (w (w 21)))) 21 (w 21+w 2)

private theorem flatDividingSubwalls_aux_raise.fast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_raise := by
  -- Use the zero register to copy a word without a test on its value.
  have copy : flatDividingSubwalls_aux_fast (fun w ↦ update w 38 (w 19)) := by
    have h := ((flatDividingSubwalls_aux_fast.minus 38 2 2).comp (flatDividingSubwalls_aux_fast.plus 38 38 19))
    simpa using h
  have h := ((flatDividingSubwalls_aux_fast.load 19 21).comp (flatDividingSubwalls_aux_fast.unless 19 38 copy)).comp
    (flatDividingSubwalls_aux_fast.plus 21 21 2)
  have eq (w : flatDividingSubwalls_aux_mem) :
      (if (update w 19 (w (w 21))) 19 < (update w 19 (w (w 21))) 38 then
        update w 19 (w (w 21)) else
        update (update w 19 (w (w 21))) 38 ((update w 19 (w (w 21))) 19)) =
      update (update w 19 (w (w 21))) 38 (max (w 38) (w (w 21))) := by
    simp only [Function.update_self,Function.update_of_ne (show (38 : ℕ) ≠ 19 by decide)]
    split
    · rename_i lt
      rw [max_eq_left lt.le]
      have same : w 38 = update w 19 (w (w 21)) 38 := by simp
      conv_rhs => arg 3; rw [same]
      simp
    · rename_i ge
      rw [max_eq_right (le_of_not_gt ge)]
  simp only [eq] at h
  unfold flatDividingSubwalls_aux_raise
  simpa using h

-- The input convention places no bound on unused registers below the
-- tables. Before doing the first scan, bound them by the stack pointer.
theorem flatDividingSubwalls_aux_pass.allocate (c d : ℕ) :
    flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_clean c) (flatDividingSubwalls_aux_initialTables c d) := by
  obtain ⟨A,a,e,start⟩ := flatDividingSubwalls_aux_startTables.fast d
  obtain ⟨C,b,f,raise⟩ := flatDividingSubwalls_aux_raise.fast
  refine ⟨flatDividingSubwalls_aux_seq A (flatDividingSubwalls_aux_skip 15 2 (flatDividingSubwalls_aux_repeatLT 21 15 C)),
    a+50*(b+1)+1,(e+1)*(f+1),?_⟩
  intro i n m lo bd pre
  obtain ⟨⟨loaded,pos,apart⟩,blank⟩ := pre
  have unit := loaded.unit
  have origin := loaded.base
  have high : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  let B := n^(e+1)
  have up : n ≤ B := Nat.le_self_pow (by omega) _
  have inc : B ≤ B^(f+1) := Nat.le_self_pow (by omega) _
  have cap : B^f ≤ B^(f+1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨boot,first⟩ := start high bd (show n^e ≤ B from Nat.pow_le_pow_right (by omega) (by omega))
  let I (k : ℕ) (w : flatDividingSubwalls_aux_mem) := flatDividingSubwalls_aux_bound B w ∧ w 21 = k ∧ flatDividingSubwalls_aux_slot d i ≤ w 38 ∧
    (∀ j, j ≠ 19 → j ≠ 21 → j ≠ 38 → w j = m j) ∧
    ∀ j < k, j ≠ 19 → j ≠ 21 → j ≠ 38 → w j ≤ w 38
  have init : I 0 (flatDividingSubwalls_aux_startTables d m) := by
    refine ⟨first.up (Nat.pow_le_pow_right (by omega) (by omega)),by simp [flatDividingSubwalls_aux_startTables],
      by simp [flatDividingSubwalls_aux_startTables,unit,origin,flatDividingSubwalls_aux_slot],?_,fun _ lt ↦ by omega⟩
    intro j _ a b
    simp [flatDividingSubwalls_aux_startTables,a,b]
  have step (k) (hk : k < flatDividingSubwalls_aux_origin i) (w) (p : I k w) :
      ∃ z, flatDividingSubwalls_aux_runs C (B^(f+1)) w b z ∧ I (k+1) z := by
    obtain ⟨bound,idx,large,fixed,seen⟩ := p
    have one := (fixed 2 (by decide) (by decide) (by decide)).trans unit
    have addr : flatDividingSubwalls_aux_raise w 38 = max (w 38) (w k) := by simp [flatDividingSubwalls_aux_raise,idx]
    have same (j) (_a : j ≠ 19) (_b : j ≠ 21) (_c : j ≠ 38) : flatDividingSubwalls_aux_raise w j = w j := by
      simp [flatDividingSubwalls_aux_raise,_a,_b,_c]
    refine ⟨_,(raise (by omega) bound cap).1,?_,by simp [flatDividingSubwalls_aux_raise,idx,one],
      large.trans (by rw [addr]; exact le_max_left _ _),
      fun j a b c ↦ (same j a b c).trans (fixed j a b c),?_⟩
    · unfold flatDividingSubwalls_aux_raise
      exact ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite (ruralDivisions_aux_boundedWrite bound (bound _))
        (max_le (bound _) (bound _))) (by omega)
    intro j lt a b c
    rw [same j a b c,addr]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|h
    · exact (seen j h a b c).trans (le_max_left _ _)
    rw [h]
    exact le_max_right _ _
  obtain ⟨w,run,bound,_,large,fixed,seen⟩ := flatDividingSubwalls_aux_counted (x := 21) (y := 15) init
    (fun _ _ _ p ↦ ⟨p.1.up inc,p.2.1,(p.2.2.2.1 15 (by decide) (by decide) (by decide)).trans origin,
      (p.2.2.2.1 2 (by decide) (by decide) (by decide)).trans unit⟩) step
  rw [pow_mul]
  have spare (j) (ge : flatDividingSubwalls_aux_origin i ≤ j) : w j = 0 := by
    have := ge
    unfold flatDividingSubwalls_aux_origin at this
    exact (fixed j (by omega) (by omega) (by omega)).trans (blank _ ge)
  have reg := fixed 1 (by decide) (by decide) (by decide)
  have same (j) (hj : flatDividingSubwalls_aux_permanent 0 i j) : w j = m j := by
    unfold flatDividingSubwalls_aux_permanent at hj
    exact fixed j (by omega) (by omega) (by omega)
  refine ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more boot inc) run) ?_,bound.up inc,
    ⟨loaded.preserve same,reg.trans pos,apart.trans_eq reg.symm⟩,large,
    fun j ge ↦ spare j ((flatDividingSubwalls_aux_slot.low d i).trans (large.trans ge)),?_⟩
  · have len : flatDividingSubwalls_aux_origin i ≤ 50*(i.u+i.m+1) := by unfold flatDividingSubwalls_aux_origin; omega
    have cost := Nat.mul_le_mul_right (b+1) len
    rw [mul_right_comm 50] at cost
    rw [add_mul,add_mul,one_mul]
    have := Nat.le_mul_of_pos_right a (show 0 < i.u+i.m+1 by omega)
    omega
  intro j _ rng
  by_cases eq : j = 38
  · exact le_of_eq (congrArg w eq)
  by_cases lt : j < flatDividingSubwalls_aux_origin i
  · exact seen _ lt (by omega) (by omega) eq
  rw [spare j (le_of_not_gt lt)]
  exact Nat.zero_le _

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

private def flatDividingSubwalls_aux_seenStep (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (e : Fin i.m) :=
  ∃ j : Fin (flatDividingSubwalls_aux_stepList i).length, j.val < k ∧ (flatDividingSubwalls_aux_stepList i).get j = e

private theorem flatDividingSubwalls_aux_seenStep.next (i : flatDividingSubwalls_aux_inp r) (j : Fin (flatDividingSubwalls_aux_stepList i).length)
    (e : Fin i.m) :
    flatDividingSubwalls_aux_seenStep i (j.val+1) e ↔ (flatDividingSubwalls_aux_stepList i).get j = e ∨ flatDividingSubwalls_aux_seenStep i j.val e := by
  constructor
  · rintro ⟨l,lt,eq⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|h
    · exact .inr ⟨l,h,eq⟩
    exact .inl (by rwa [← Fin.ext h])
  rintro (h|⟨l,lt,h⟩)
  · exact ⟨j,Nat.lt_succ_self _,h⟩
  exact ⟨l,lt.trans (Nat.lt_succ_self _),h⟩

private theorem flatDividingSubwalls_aux_seenStep.last (i : flatDividingSubwalls_aux_inp r) (e : Fin i.m) :
    flatDividingSubwalls_aux_seenStep i (flatDividingSubwalls_aux_stepList i).length e ↔ e ∈ i.H.steps := by
  have mem : e ∈ flatDividingSubwalls_aux_stepList i ↔ e ∈ i.H.steps := by simp [flatDividingSubwalls_aux_stepList]
  rw [← mem,List.mem_iff_get]
  exact ⟨fun ⟨j,_,h⟩ ↦ ⟨j,h⟩,fun ⟨j,h⟩ ↦ ⟨j,j.isLt,h⟩⟩

def flatDividingSubwalls_aux_wallFlag (z : flatDividingSubwalls_aux_rowIndex r .edges) := flatDividingSubwalls_aux_flag (z.2 ∈ z.1.H.steps)

-- One scan clears the edge column and one scan of the supplied list
-- sets its wall entries. Multiple edges keep their distinct indices.
theorem flatDividingSubwalls_aux_archive.steps (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_withColumn P c .edges flatDividingSubwalls_aux_wallFlag) := by
  have clear := a.fill gap (t := .edges) (flatDividingSubwalls_aux_key.const 0) (fun _ ↦ Nat.zero_le _)
  let J (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (w : flatDividingSubwalls_aux_mem) := P i w ∧ ∀ e : Fin i.m,
    w (flatDividingSubwalls_aux_slot c i+e.val) = flatDividingSubwalls_aux_flag (flatDividingSubwalls_aux_seenStep i k e)
  let dest (z : flatDividingSubwalls_aux_rowIndex r .steps) := flatDividingSubwalls_aux_slot c z.1 + ((flatDividingSubwalls_aux_stepList z.1).get z.2).val
  have get : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J .steps) dest := by
    have base := flatDividingSubwalls_aux_key.slot c (Q := flatDividingSubwalls_aux_rowAt P .steps) Sigma.fst
      (fun _ _ p ↦ a.stable.heap _ _ p.1)
    exact (base.add a.stable.step).pull id fun _ _ p ↦ ⟨p.1.1,p.2⟩
  have low (z : flatDividingSubwalls_aux_rowIndex r .steps) : 38 < dest z :=
    (flatDividingSubwalls_aux_slot.big c z.1).trans_le (Nat.le_add_right _ _)
  have high (z : flatDividingSubwalls_aux_rowIndex r .steps) (w) (p : P z.1 w) : dest z < w 38 := by
    have size : flatDividingSubwalls_aux_slot (c+1) z.1 ≤ w 38 :=
      (flatDividingSubwalls_aux_slot.mono gap z.1).trans (a.size _ _ p).room
    have end' := flatDividingSubwalls_aux_slot.ends c z.1 .edges
    have lt := ((flatDividingSubwalls_aux_stepList z.1).get z.2).isLt
    change flatDividingSubwalls_aux_slot c z.1+z.1.m < _ at end'
    unfold dest
    omega
  apply clear.seq
  apply flatDividingSubwalls_aux_pass.scan .steps J dest _ get (flatDividingSubwalls_aux_key.const 1)
  · rintro i w ⟨p,zero⟩
    refine ⟨a.stable.keep i w _ p ?_,?_⟩
    · intro j _ rng
      simp [show j ≠ 20 by omega,show j ≠ 21 by omega]
    intro e
    have h := flatDividingSubwalls_aux_slot.big c i
    have b : w (flatDividingSubwalls_aux_slot c i+e.val) = 0 := zero e
    simp [flatDividingSubwalls_aux_flag,flatDividingSubwalls_aux_seenStep,show flatDividingSubwalls_aux_slot c i+e.val ≠ 20 by omega,
      show flatDividingSubwalls_aux_slot c i+e.val ≠ 21 by omega,b]
  · exact fun _ _ _ p ↦ a.stable.heap _ _ p.1
  · intro z w p
    have lo := low z
    have hi := high z w p.1.1
    exact ⟨by omega,by omega,by omega,by omega,by omega,hi,by omega⟩
  · intro z w p
    have lo := low z
    have hi := high z w p.1.1
    have written : P z.1 (update w (dest z) 1) := by
      apply a.retain _ _ _ p.1.1 ((a.size _ _ p.1.1).set (by omega) hi (by omega))
      intro j hj
      have le : flatDividingSubwalls_aux_slot c z.1 ≤ dest z := Nat.le_add_right _ _
      unfold flatDividingSubwalls_aux_permanent at hj
      exact Function.update_of_ne (by omega) _ _
    refine ⟨a.stable.keep _ _ _ written ?_,?_⟩
    · intro j _ rng
      simp [flatDividingSubwalls_aux_tick,Function.update_apply,show j ≠ 19 by omega,show j ≠ 21 by omega]
    intro e
    have b := flatDividingSubwalls_aux_slot.big c z.1
    erw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega),flatDividingSubwalls_aux_seenStep.next z.1 z.2 e]
    by_cases eq : (flatDividingSubwalls_aux_stepList z.1).get z.2 = e
    · simp [dest,eq,flatDividingSubwalls_aux_flag]
    have ne : flatDividingSubwalls_aux_slot c z.1+e.val ≠ dest z :=
      fun h ↦ eq (Fin.ext (Nat.add_left_cancel h.symm))
    rw [Function.update_of_ne ne,Function.update_of_ne (by omega),p.1.2 e]
    simp [eq]
  rintro i w ⟨p,seen⟩
  refine ⟨p,fun e ↦ ?_⟩
  change w (flatDividingSubwalls_aux_slot c i+e.val) = flatDividingSubwalls_aux_flag (e ∈ i.H.steps)
  erw [← flatDividingSubwalls_aux_seenStep.last i e]
  exact seen e

theorem flatDividingSubwalls_aux_archive.readSteps (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) :
    flatDividingSubwalls_aux_maskKey (flatDividingSubwalls_aux_withColumn P c .edges flatDividingSubwalls_aux_wallFlag) .edges (fun i ↦ i.H.steps) := by
  have s := (a.append .edges flatDividingSubwalls_aux_wallFlag).stable
  exact flatDividingSubwalls_aux_column.read (c := c) (t := .edges) (v := flatDividingSubwalls_aux_wallFlag)
    (Q := flatDividingSubwalls_aux_rowAt (flatDividingSubwalls_aux_withColumn P c .edges flatDividingSubwalls_aux_wallFlag) .edges) Sigma.fst
    (fun _ _ p ↦ s.heap _ _ p.1) (fun z _ p ↦
      (flatDividingSubwalls_aux_slot.mono gap z.1).trans (a.size _ _ p.1.1).room)
    (fun _ _ p ↦ p.1.2) Sigma.snd (s.row .edges)

end

section

open Set

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
    {S X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

private def flatDividingSubwalls_aux_edgesOf (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)) (z : flatDividingSubwalls_aux_rowIndex r .edges) :=
  flatDividingSubwalls_aux_flag (z.2 ∈ A z.1)

private def flatDividingSubwalls_aux_cellsOf (S X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (z : flatDividingSubwalls_aux_rowIndex r .vertices) :=
  flatDividingSubwalls_aux_stateOf (S z.1) (X z.1) z.2

private def flatDividingSubwalls_aux_pump (c : ℕ) (w : flatDividingSubwalls_aux_mem) := update (flatDividingSubwalls_aux_wire c w) 37 0

private theorem flatDividingSubwalls_aux_pump.fast (c : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_pump c) := by
  unfold flatDividingSubwalls_aux_pump
  simpa using (flatDividingSubwalls_aux_wireFast c).comp (flatDividingSubwalls_aux_fast.minus 37 2 2)

private structure flatDividingSubwalls_aux_floodReady (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (c : ℕ)
    (A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)) (S X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (i : flatDividingSubwalls_aux_inp r) (M : flatDividingSubwalls_aux_mem) : Prop where
  orig : P i M
  bound : flatDividingSubwalls_aux_bound (M 38) M
  net : flatDividingSubwalls_aux_network i.G (A i) (M 38) M
  seed : flatDividingSubwalls_aux_visiting M (S i) (X i) M
  start : M 26 = flatDividingSubwalls_aux_slot (c+2) i

private theorem flatDividingSubwalls_aux_pump.start (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (inside : ∀ i, X i ⊆ S i) :
    flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_withColumn (flatDividingSubwalls_aux_withColumn P c .edges (flatDividingSubwalls_aux_edgesOf A)) (c+2) .vertices
      (flatDividingSubwalls_aux_cellsOf S X)) (flatDividingSubwalls_aux_floodReady P c A S X) := by
  apply flatDividingSubwalls_aux_pass.fixed (flatDividingSubwalls_aux_pump.fast c)
  rintro i w ⟨⟨p,flags⟩,seed⟩
  let M := flatDividingSubwalls_aux_pump c w
  have base := a.base i w p
  have lim := a.size i w p
  have room := (flatDividingSubwalls_aux_slot.mono gap i).trans lim.room
  have low := flatDividingSubwalls_aux_slot.low c i
  have big := flatDividingSubwalls_aux_slot.big c i
  have slots : flatDividingSubwalls_aux_slot c i + i.m ≤ flatDividingSubwalls_aux_slot (c+2) i ∧
      flatDividingSubwalls_aux_slot (c+1) i ≤ w 38 ∧ flatDividingSubwalls_aux_slot (c+2) i + i.u ≤ w 38 := by
    simp only [flatDividingSubwalls_aux_slot.next] at room ⊢
    unfold flatDividingSubwalls_aux_origin at room ⊢
    omega
  have e : M 27 = flatDividingSubwalls_aux_slot c i := by simp [M,flatDividingSubwalls_aux_pump,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have y : M 35 = flatDividingSubwalls_aux_slot (c+1) i := by
    rw [flatDividingSubwalls_aux_slot.next]
    simp [M,flatDividingSubwalls_aux_pump,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have s : M 26 = flatDividingSubwalls_aux_slot (c+2) i := by
    rw [flatDividingSubwalls_aux_slot.next,flatDividingSubwalls_aux_slot.next]
    simp [M,flatDividingSubwalls_aux_pump,flatDividingSubwalls_aux_wire,base.unit,base.base,flatDividingSubwalls_aux_slot]
  have keep (j) (hj : j < 19 ∧ j ≠ 3 ∨ 38 ≤ j) : M j = w j :=
    (Function.update_of_ne (show j ≠ 37 by omega) _ _).trans (flatDividingSubwalls_aux_wireKeep c w j hj)
  have top : M 38 = w 38 := keep _ (.inr le_rfl)
  have bound : flatDividingSubwalls_aux_bound (M 38) M := by
    intro j
    rw [top]
    by_cases tmp : j = 3 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 37
    · rcases tmp with rfl|rfl|rfl|rfl|rfl <;> simp [M,flatDividingSubwalls_aux_pump,flatDividingSubwalls_aux_wire]
    by_cases cols : j = 26 ∨ j = 27 ∨ j = 35
    · rcases cols with rfl|rfl|rfl <;> omega
    have le := lim.bound j (by omega) (by omega)
    simpa [M,flatDividingSubwalls_aux_pump,flatDividingSubwalls_aux_wire,show j ≠ 3 by omega,show j ≠ 19 by omega,
      show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 26 by omega,
      show j ≠ 27 by omega,show j ≠ 35 by omega,show j ≠ 37 by omega] using le
  have h : P i M := by
    refine a.retain i w _ p ⟨lim.room.trans_eq top.symm,?_,fun j _ _ ↦ bound j⟩ ?_
    · intro j hj
      have := lim.big
      exact (keep _ (.inr (by omega))).trans (lim.spare _ (by omega))
    intro j hj
    unfold flatDividingSubwalls_aux_permanent at hj
    exact keep _ (by omega)
  change flatDividingSubwalls_aux_floodReady P c A S X i M
  refine ⟨h,bound,(a.base i M h).network (by omega) (by omega) ?_ (by omega),
    ⟨inside i,fun _ _ _ ↦ rfl,?_⟩,s⟩
  · intro j
    rw [e]
    exact (keep _ (.inr (by omega))).trans (flags j)
  intro j
  rw [s]
  have := flatDividingSubwalls_aux_slot.big (c+2) i
  exact (keep _ (.inr (by omega))).trans (seed j)

end

section

variable {c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    {A : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.m)}
    {S X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

theorem flatDividingSubwalls_aux_archive.reserve (a : flatDividingSubwalls_aux_archive c d P) :
    flatDividingSubwalls_aux_archive (c+1) d P :=
  ⟨a.base,a.size,fun i w z p lim keep ↦ a.retain i w z p lim
    fun j hj ↦ keep j (hj.mono (Nat.le_succ c))⟩

private theorem flatDividingSubwalls_aux_pump.run (a : flatDividingSubwalls_aux_archive c d P) :
    flatDividingSubwalls_aux_schedule r (flatDividingSubwalls_aux_floodReady P c A S X)
      (flatDividingSubwalls_aux_withColumn P (c+2) .vertices
        (flatDividingSubwalls_aux_cellsOf S (fun i ↦ flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i)))) := by
  obtain ⟨C,k,e,run⟩ := flatDividingSubwalls_aux_floodProgram
  refine ⟨C,k,e+1,?_⟩
  intro i n M lo b pre
  obtain ⟨z,exec,bz,v⟩ := run pre.net pre.seed pre.bound
  have lim := a.size i M pre.orig
  have high := lim.big
  have inc : n ≤ n^(e+1) := Nat.le_self_pow (by omega) _
  have up := (Nat.pow_le_pow_left (b 38) e).trans
    (Nat.pow_le_pow_right (by unfold flatDividingSubwalls_aux_origin at lo; omega : 0 < n) (Nat.le_succ e))
  have start := pre.start
  have low := (flatDividingSubwalls_aux_slot.big (c+2) i).trans_eq start.symm
  have large : M 26+i.u ≤ M 38 := pre.net.room
  have equal : z 38 = M 38 := v.fixed 38 (.inr (by decide)) (.inl low)
  refine ⟨z,flatDividingSubwalls_aux_more exec up,bz.up ((b 38).trans inc),?_,?_⟩
  · have small : flatDividingSubwalls_aux_limits d i z := by
      refine ⟨lim.room.trans_eq equal.symm,?_,fun j _ _ ↦ (bz j).trans_eq equal.symm⟩
      intro j hj
      rw [v.fixed _ (.inr (by omega)) (.inr (by omega))]
      exact lim.spare j (by omega)
    apply a.retain i M _ pre.orig small
    intro j hj
    have succ : flatDividingSubwalls_aux_slot c i ≤ M 26 :=
      (flatDividingSubwalls_aux_slot.mono (show c ≤ c+2 by omega) i).trans_eq start.symm
    unfold flatDividingSubwalls_aux_permanent at hj
    exact v.fixed _ (by omega) (.inl (by omega))
  intro j
  change z (flatDividingSubwalls_aux_slot (c+2) i+j.val) = _
  rw [← start]
  exact v.states j

private theorem flatDividingSubwalls_aux_archive.flood (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (inside : ∀ i, X i ⊆ S i) :
    flatDividingSubwalls_aux_schedule r P (flatDividingSubwalls_aux_withColumn P (c+2) .vertices
      (flatDividingSubwalls_aux_cellsOf S (fun i ↦ flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i)))) := by
  have key : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P .vertices) (flatDividingSubwalls_aux_cellsOf S X) :=
    flatDividingSubwalls_aux_pred.choose seed (flatDividingSubwalls_aux_key.const 2)
      (flatDividingSubwalls_aux_pred.choose allow (flatDividingSubwalls_aux_key.const 1) (flatDividingSubwalls_aux_key.const 0))
  have first := a.fill (by omega) (t := .edges) (v := flatDividingSubwalls_aux_edgesOf A) edges
    (fun z ↦ flatDividingSubwalls_aux_flag.small z.1 _)
  have mid := (a.append .edges (flatDividingSubwalls_aux_edgesOf A)).reserve
  have second := mid.fill (by omega) (t := .vertices) (v := flatDividingSubwalls_aux_cellsOf S X)
    (key.pull id (fun _ _ p ↦ ⟨p.1.1,p.2⟩)) (by
      intro z
      unfold flatDividingSubwalls_aux_cellsOf flatDividingSubwalls_aux_stateOf flatDividingSubwalls_aux_origin
      split_ifs <;> omega)
  exact ((first.seq second).seq (flatDividingSubwalls_aux_pump.start a gap inside)).schedule.seq
    (flatDividingSubwalls_aux_pump.run a)

theorem flatDividingSubwalls_aux_archive.reach (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (edges : flatDividingSubwalls_aux_maskKey P .edges A) (allow : flatDividingSubwalls_aux_maskKey P .vertices S)
    (seed : flatDividingSubwalls_aux_maskKey P .vertices X) (inside : ∀ i, X i ⊆ S i) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i)) := by
  let T (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_reached i.G (S i) (A i) (X i)
  let Q := flatDividingSubwalls_aux_withColumn P (c+2) .vertices (flatDividingSubwalls_aux_cellsOf S T)
  have ready : flatDividingSubwalls_aux_archive (c+3) d Q :=
    a.reserve.reserve.append .vertices (flatDividingSubwalls_aux_cellsOf S T)
  refine ⟨Q,a.flood gap edges allow seed inside,ready,fun _ _ h ↦ h.1,?_⟩
  have s := ready.stable
  have read := flatDividingSubwalls_aux_column.read (c := c+2) (t := .vertices) (v := flatDividingSubwalls_aux_cellsOf S T)
    (Q := flatDividingSubwalls_aux_rowAt Q .vertices) Sigma.fst (fun _ _ p ↦ s.heap _ _ p.1)
    (fun z _ p ↦ (flatDividingSubwalls_aux_slot.mono gap z.1).trans (ready.size _ _ p.1).room)
    (fun _ _ p ↦ p.1.2) Sigma.snd (s.row .vertices)
  apply (read.eq (flatDividingSubwalls_aux_key.const 2)).congr
  intro z
  change flatDividingSubwalls_aux_stateOf (S z.1) (T z.1) z.2 = 2 ↔ z.2 ∈ T z.1
  unfold flatDividingSubwalls_aux_stateOf
  split_ifs <;> first | exact iff_of_true rfl (by assumption) | exact iff_of_false (by decide) (by assumption)

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ} {t : flatDividingSubwalls_aux_port}

def flatDividingSubwalls_aux_before (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))) (z : flatDividingSubwalls_aux_rowIndex r t) :=
  flatDividingSubwalls_aux_prefixSize (X z.1) z.2.val

-- A scan can read the partial result of the preceding row.
-- The extra word in a slot is reserved for the last update.
theorem flatDividingSubwalls_aux_archive.prefix (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (F : flatDividingSubwalls_aux_inp r → ℕ → ℕ) (small : ∀ i j, F i j ≤ flatDividingSubwalls_aux_origin i)
    (init : flatDividingSubwalls_aux_key P (fun i ↦ F i 0))
    (step : ∀ {Q : flatDividingSubwalls_aux_rowIndex r t → flatDividingSubwalls_aux_mem → Prop},
      (∀ z w, Q z w → flatDividingSubwalls_aux_rowAt P t z w) →
      flatDividingSubwalls_aux_key Q (fun z ↦ F z.1 z.2.val) → flatDividingSubwalls_aux_key Q (fun z ↦ F z.1 (z.2.val+1))) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_withColumn P c t (fun z ↦ F z.1 z.2.val)) := by
  have clear := a.fill gap (t := t) (init.pull (Q := flatDividingSubwalls_aux_rowAt P t) Sigma.fst (fun _ _ h ↦ h.1))
    (fun z ↦ small z.1 0)
  let J (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (w : flatDividingSubwalls_aux_mem) := P i w ∧
    ∀ j : Fin (t.len i), j.val ≤ k → w (flatDividingSubwalls_aux_slot c i+j.val) = F i j.val
  let addr (z : flatDividingSubwalls_aux_rowIndex r t) := flatDividingSubwalls_aux_slot c z.1 + z.2.val
  let val (z : flatDividingSubwalls_aux_rowIndex r t) := F z.1 (z.2.val+1)
  have sub (z w) (p : flatDividingSubwalls_aux_scanAt J t z w) : flatDividingSubwalls_aux_rowAt P t z w := ⟨p.1.1,p.2⟩
  have bounds (z w) (p : flatDividingSubwalls_aux_scanAt J t z w) : 38 < addr z ∧ addr z+1 < w 38 ∧ val z ≤ w 38 := by
    have low := flatDividingSubwalls_aux_slot.big c z.1
    have end' := (flatDividingSubwalls_aux_slot.ends c z.1 t).trans_le
      ((flatDividingSubwalls_aux_slot.mono gap z.1).trans (a.size _ _ p.1.1).room)
    have lt := z.2.isLt
    have ge := (a.stable.heap _ _ p.1.1).gap
    unfold addr
    exact ⟨by omega,by omega,(small _ _).trans ge⟩
  have base := flatDividingSubwalls_aux_key.slot c (Q := flatDividingSubwalls_aux_rowAt P t) Sigma.fst (fun _ _ p ↦ a.stable.heap _ _ p.1)
  have index : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J t) addr := (base.add (a.stable.row t)).pull id sub
  have prev : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J t) (fun z ↦ F z.1 z.2.val) := by
    apply index.peek
    intro z w p
    obtain ⟨lo,hi,_⟩ := bounds z w p
    exact ⟨by omega,by omega,by omega,by omega,p.1.2 z.2 le_rfl⟩
  have value : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt J t) val :=
    step sub prev
  apply clear.seq
  apply flatDividingSubwalls_aux_pass.scan t J _ val (index.add (flatDividingSubwalls_aux_key.const 1)) value
  · rintro i w ⟨p,h⟩
    refine ⟨a.stable.keep _ _ _ p ?_,?_⟩
    · intro j _ rng
      simp [show j ≠ 20 by omega,show j ≠ 21 by omega]
    intro j hj
    have big := flatDividingSubwalls_aux_slot.big c i
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),h]
    simp only [Nat.eq_zero_of_le_zero hj]
  · exact fun _ _ _ p ↦ a.stable.heap _ _ p.1
  · intro z w p
    obtain ⟨lo,hi,le⟩ := bounds z w p
    exact ⟨by omega,by omega,by omega,by omega,by omega,hi,le⟩
  · intro z w p
    obtain ⟨lo,hi,le⟩ := bounds z w p
    have write : P z.1 (update w (addr z+1) (val z)) := by
      apply a.retain _ _ _ p.1.1 ((a.size _ _ p.1.1).set (by omega) hi le)
      intro j hj
      unfold flatDividingSubwalls_aux_permanent at hj
      unfold addr at lo ⊢
      exact Function.update_of_ne (by omega) _ _
    refine ⟨a.stable.keep _ _ _ write ?_,?_⟩
    · intro j _ rng
      simp [flatDividingSubwalls_aux_tick,Function.update_apply,show j ≠ 19 by omega,show j ≠ 21 by omega]
    intro j hj
    have big := flatDividingSubwalls_aux_slot.big c z.1
    rw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega)]
    rcases Nat.lt_or_eq_of_le hj with lt|eq
    · have diff : flatDividingSubwalls_aux_slot c z.1+j.val ≠ addr z+1 := by unfold addr; omega
      rw [Function.update_of_ne diff,Function.update_of_ne (by omega)]
      exact p.1.2 j (by omega)
    rw [eq,← add_assoc]
    simp [addr,val]
  exact fun _ _ p ↦ ⟨p.1,fun j ↦ p.2 j j.isLt.le⟩

-- The rank column is shifted one place: a row reads the preceding
-- partial sum and writes the next one. The stride has one extra cell
-- even when the column contains every edge.
theorem flatDividingSubwalls_aux_archive.rank (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (mask : flatDividingSubwalls_aux_maskKey P t X) :
    flatDividingSubwalls_aux_pass r P (flatDividingSubwalls_aux_withColumn P c t (flatDividingSubwalls_aux_before X)) := by
  apply a.prefix gap (fun i ↦ flatDividingSubwalls_aux_prefixSize (X i))
  · intro i k
    have := t.shorter i
    unfold flatDividingSubwalls_aux_origin
    exact (flatDividingSubwalls_aux_prefixSize.le _ _).trans (by omega)
  · exact (flatDividingSubwalls_aux_key.const 0).congr fun i ↦ (flatDividingSubwalls_aux_prefixSize.zero (X i)).symm
  intro Q sub prev
  exact (prev.add (flatDividingSubwalls_aux_key.pull mask id sub)).congr fun z ↦ (flatDividingSubwalls_aux_prefixSize.next (X z.1) z.2).symm

end

section

open Set

variable {H : Wall G r} {p t k : ℕ} {X : Set U}

theorem flatDividingSubwalls_aux_pick (S : Set (Fin n)) (size : t ≤ S.ncard) :
    ∃ f : Fin t ↪ Fin n, ∀ i, f i ∈ S := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin t) (β := S)
    (by rw [Fintype.card_fin,fintypeCard_eq_ncard]; exact size)
  exact ⟨⟨fun i ↦ (e i).val,fun _ _ h ↦ e.injective (Subtype.ext h)⟩,fun i ↦ (e i).property⟩

private theorem flatDividingSubwalls_aux_lost [Finite U] (W : Fin n → Wall G (h+1))
    (apart : Pairwise (fun i j ↦ Disjoint (W i).vertices (W j).vertices)) :
    {i | ¬ Disjoint X (W i).vertices}.ncard ≤ X.ncard := by
  let L := {i | ¬ Disjoint X (W i).vertices}
  choose v vx vw using fun i : L ↦ not_disjoint_iff.mp i.property
  have inj : Injective v := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (apart (fun h ↦ ne (Subtype.ext h))) (vw i) (eq.symm ▸ vw j)
  have count := ncard_le_ncard (show range v ⊆ X from range_subset_iff.mpr vx)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at count
  exact count

-- Graph Minors XIII (9.6). Among the dividing walls, a deleted
-- vertex disqualifies at most one of the flat candidates.
theorem flatDividingSubwalls_aux_choose [Finite U] (W : Fin n → Wall G (h+1))
    (small : X.ncard < p.choose 2) (many : t + p.choose 2 + k ≤ n)
    (apart : Pairwise (fun i j ↦ Disjoint (W i).vertices (W j).vertices))
    (sub : ∀ i, subwall H (W i))
    (div : ∀ i, dividing H (W i) (G.induced Xᶜ ∪ H.steps)) :
    (∃ f : Fin t ↪ Fin n, flatFamily H p t h X (W ∘ f)) ∨
    (∃ f : Fin k ↪ Fin n, ∀ i, ¬ (W (f i)).flat (G.induced Xᶜ ∪ H.steps)) := by
  let bad := {i | ¬ (W i).flat (G.induced Xᶜ ∪ H.steps)}
  let lost := {i | ¬ Disjoint X (W i).vertices}
  by_cases plenty : k ≤ bad.ncard
  · exact .inr (flatDividingSubwalls_aux_pick bad plenty)
  have bound : lost.ncard ≤ X.ncard := flatDividingSubwalls_aux_lost W apart
  have add := ncard_union_le bad lost
  have size := ncard_add_ncard_compl (bad ∪ lost)
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at size
  obtain ⟨f,hf⟩ := flatDividingSubwalls_aux_pick (bad ∪ lost)ᶜ (show t ≤ _ by omega)
  left
  refine ⟨f,small,fun _ _ ne ↦ apart (f.injective.ne ne),fun i ↦ ⟨sub _,?_,?_,div _⟩⟩
  · exact by_contra fun hn ↦ hf i (.inr hn)
  exact by_contra fun hn ↦ hf i (.inl hn)

-- The crosses returned by the searches have precisely the separation
-- required by Graph Minors XIII (9.1).
end

section

open Set

variable {p k l s : ℕ} {H : Wall G r}

-- Graph Minors XIII, Section 7. The separation relation is only used
-- on the ends in H. The centre may itself belong to H.
def flatDividingSubwalls_aux_star (H : Wall G r) (l : ℕ) (far : U → U → Prop) (A : Set E) (v : U) :=
  ∃ (u : Fin l → U) (P : Fin l → Path G),
    (∀ i, u i ∈ H.vertices ∧ v ≠ u i ∧ (P i).between v (u i) ∧
      Disjoint (P i).internal H.vertices ∧ range (P i).e ⊆ A \ H.steps) ∧
    Pairwise (fun i j ↦ far (u i) (u j)) ∧
    Pairwise (fun i j ↦ Disjoint (range (P i).v \ {v}) (range (P j).v \ {v}))

theorem flatDividingSubwalls_aux_newCenter {far : U → U → Prop} {X : Set U} {v : U} (pos : 0 < l)
    (star : flatDividingSubwalls_aux_star H l far (G.induced Xᶜ ∪ H.steps) v) :
    v ∉ X ∧ flatDividingSubwalls_aux_star H l far univ v := by
  obtain ⟨u,P,arms,sep,apart⟩ := star
  constructor
  · let i : Fin l := ⟨0,pos⟩
    obtain ⟨_,ne,⟨first,last⟩,_,uses⟩ := arms i
    have len : 0 < (P i).len := by
      by_contra! hz
      exact ne (first.symm.trans ((congrArg (P i).v (show 0 = Fin.last (P i).len from
        Fin.ext (by simp; omega))).trans last))
    let j : Fin (P i).len := ⟨0,len⟩
    have step := uses (mem_range_self j)
    have off := ((flatDividingSubwalls_aux_incident ((P i).step j)).mp (step.1.resolve_right step.2)).1
    rwa [← first]
  refine ⟨u,P,?_,sep,apart⟩
  intro i
  obtain ⟨a,b,c,d,e⟩ := arms i
  exact ⟨a,b,c,d,fun _ h ↦ ⟨trivial,(e h).2⟩⟩

-- Graph Minors XIII (9.3) and (9.4). Accumulate the centres, restoring
-- all steps of H at each iteration. The two alternatives used in the
-- loop are (7.7) at the stopping bound and (9.2) on the failed tests.
end

section

open Set

-- Graph Minors XIII (9.6), choice of the subwalls. Translate every
-- elementary link and retain its entire path in the supplied subdivision.
def flatDividingSubwalls_aux_gap (H : Wall G r) (d : ℕ) (u v : U) :=
  ∀ p q, H.owns p u → H.owns q v → d < wallDist p q

end
end GroupOptimization.DeltaModularIP.Disk

end
