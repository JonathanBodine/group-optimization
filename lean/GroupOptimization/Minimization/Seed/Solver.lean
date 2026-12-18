import GroupOptimization.Minimization.Seed.Samples

namespace GroupOptimization.GroupSFM.Machine.Seed

open Restricted

variable {Ω : Type*} {E : Env Ω}

/-- A charged call of an arithmetic expression whose rational unit has
already been obtained. The inserted step only measures the unit itself. -/
theorem start {A : Type*} {D : Env A} {x : A → Value} {π : Ω → A}
    (h : Machine.SP D x) (l : Lift E D π)
    (unit : SP E (fun _ ↦ .rat 1)) : SP E (fun u ↦ x (π u)) := by
  obtain ⟨p,a,he,ha,_⟩ := unit.both l.src
  obtain ⟨q,b,hf,hb,_⟩ := h
  let c := fun u ↦ (Cost.step (.rat 1) (.rat 1)).join (b (π u))
  have hc : Fit E c := by
    have ht := hb.time.pull π
    have hw := hb.bits.pull π
    rw [← l.dim] at ht hw
    constructor
    · exact ((Small.const 9).add ht).add (.const 1)
    · refine (Small.const 3).max (hw.restrict ?_)
      exact fun u B hu ↦ ⟨l.pre u B hu.1, (le_max_right _ _).trans hu.2⟩
  refine ⟨seq p (restart (compile q)), _, fun u ↦ .comp (he u) ?_, ha.join hc,
    fun _ _ _ ↦ trivial⟩
  rw [l.oracle]
  exact .start (translated (hf _))

theorem ordinary :
    ∃ ans : ∀ I : Restricted, Reply (Fin I.n) ℚ,
      Machine.SP env (fun I ↦ .reply (ans I)) ∧ ∀ I, Answer I.family I.f (ans I) := by
  have h : Machine.SP env input := Machine.Run.arg env
  refine ⟨_, access.evaluatesOn.ordinary submodular h.fst h.snd.fst h.snd.snd, fun I ↦ ?_⟩
  have aux (a : Reply (Fin I.n) ℚ) (ha : OptimalReply I.family I.f a) :
      Answer I.family I.f a := by
    rcases a with _ | ⟨X,z⟩
    · exact ha
    · exact ⟨⟨ha.1.1, fun Y hY ↦ ha.1.2 Y hY⟩, ha.2⟩
  exact aux _ (pinned_correct I.submodular)

theorem encoded {n : Ω → ℕ} {a : ∀ u, Reply (Fin (n u)) ℚ}
    (h : SP E (fun u ↦ .reply (a u))) :
    SP E (fun u ↦ .minimumReply (a u)) := by
  have len := h.fst.holds.ite (Run.one E) (Run.zero E)
  have len' : SP E (fun u ↦ .idx (a u).toList.length) :=
    len.congr fun u ↦ by cases a u <;> rfl
  refine len'.vec fun D l _ ↦ (h.snd.pull l).congr ?_
  rintro ⟨u,i⟩
  simp only
  have entry (t : Reply (Fin (n u)) ℚ) (j : Fin t.toList.length) :
      t.getD (∅,0) = t.toList.get j := by
    cases t with
    | none => exact Fin.elim0 j
    | some v =>
      have e : j = (⟨0, by simp⟩ : Fin (some v).toList.length) := by
        apply Fin.ext
        have h := j.isLt
        simp at h
        exact h
      rw [e]
      rfl
  exact congrArg (fun z ↦ Value.pair (.mask z.1) (.rat z.2)) (entry (a u) i)

def live (I : Restricted) :=
  I.d.empty = false ∧ Disjoint (I.d.closure (I.d.required ∪ I.P)) (I.d.excluded ∪ I.Q)

instance (I : Restricted) : Decidable (live I) := by unfold live; infer_instance

def rows (I : Restricted) := I.d.rows I.P I.Q

def sample (I : Restricted) := scan (rows I) I.f I.n

def top (I : Restricted) := (rows I).inside Finset.univ

def result (a : ∀ I : Restricted, Reply (Fin I.n) ℚ) (I : Restricted) :=
  if live I then
    if sample I = 0 then some (top I, I.f (top I)) else a I
  else none

theorem correct (a : ∀ I : Restricted, Reply (Fin I.n) ℚ)
    (ha : ∀ I, Answer I.family I.f (a I)) (I : Restricted) :
    Answer I.family I.f (result a I) := by
  unfold result
  split
  next h =>
    split
    next he =>
      exact sample_optimum he (I.d.rows_represent h.1 h.2) (pin_ring I.d.ring _ _) I.submodular
    next => exact ha I
  next h =>
    have := I.d.build_correct I.P I.Q
    unfold live at h
    rw [Presentation.build, ite_eq_right h] at this
    exact this

theorem solve :
    ∃ a : ∀ I : Restricted, Reply (Fin I.n) ℚ,
      SP env (fun I ↦ .minimumReply (a I)) ∧ ∀ I, Answer I.family I.f (a I) := by
  obtain ⟨a,h,ha⟩ := ordinary
  refine ⟨result a, ?_, correct a ha⟩
  have src : SP env input := Run.arg env
  have test : SP env (fun I ↦ .bit (decide (live I))) :=
    src.fst.inhabited src.snd.fst src.snd.snd
  apply test.branch
  · let D := env.on live
    have l := liftOn env live
    have rep (u : {I // live I}) : Represents u.val.family (rows u.val) :=
      u.val.d.rows_represent u.2.1 u.2.2
    have hr (u : {I // live I}) := pin_ring u.val.d.ring u.val.P u.val.Q
    have ho (u : {I // live I}) : D.oracle u = ⟨u.val.n, fun X ↦ X ∈ u.val.family, u.val.f⟩ := rfl
    have ht : SP D (fun u ↦ .table (rows u.val)) :=
      (src.fst.rowTable src.snd.fst src.snd.snd).pull l
    have hs : SP D (fun u ↦ .rat (sample u.val)) := (ht.scanRows rep hr ho).forget
    apply hs.isZero.branch
    · have k := liftOn D fun u ↦ sample u.val = 0
      have hm : SP D (fun u ↦ .mask (top u.val)) := ht.inside ht.fst.len.univ
      have hz := hm.ask ho fun u ↦ (rep u).inside_mem (hr u) _
      have pos : SP D (fun u ↦ .reply (some (top u.val, u.val.f (top u.val)))) :=
        (Run.yes D).both (hm.both hz)
      exact ((encoded pos).pull k).congr fun u ↦ by simp only [result, ite_eq_left u.1.2, ite_eq_left u.2]
    · have k := liftOn D fun u ↦ ¬sample u.val = 0
      have val := hs.pull k
      have unit := (val.divQ val fun u ↦ u.2).congr
        (y := fun _ ↦ .rat 1) (fun u ↦ by rw [div_self u.2])
      have ans := start h (k.trans l) unit
      exact (encoded (a := fun u ↦ a u.1.1) ans).congr fun u ↦ by
        simp only [result, ite_eq_left u.1.2, ite_eq_right u.2]
  · let D := env.on fun I ↦ ¬ live I
    have empty : SP D (fun u ↦ .minimumReply (none : Reply (Fin u.1.n) ℚ)) := by
      refine (Run.zero D).vec ?_
      exact fun _ _ _ ↦ (Run.no _).congr fun i ↦ Fin.elim0 i.2
    exact empty.congr fun u ↦ by simp only [result, ite_eq_right u.2]

end GroupOptimization.GroupSFM.Machine.Seed
