import GroupOptimization.Minimization.Seed.Flat

namespace GroupOptimization.GroupSFM.Machine.Seed.Labels

open Problem
attribute [local instance] Problem.add

variable (I : Problem.{0})

def table := I.d.rows ∅ ∅

def price := scan (table I) I.f I.n

noncomputable def result (r : I.G) :=
  if Flat.ok I ∅ then
    if price I = 0 then Flat.answer I r else I.solution r
  else none

def output (a : I.G → Reply (Fin I.n) ℚ) :=
  Value.vec I.m fun i ↦ .minimumReply (a (I.e i))

theorem rep (h : Flat.ok I ∅) : Represents I.d.family (table I) := by
  have e : pin I.d.family ∅ ∅ = I.d.family := by ext; simp [pin]
  rw [← e]
  exact I.d.rows_represent h.1 h.2

theorem correct (r : I.G) : Answer (fiber I.d.family I.g r) I.f (result I r) := by
  have aux (a : Reply (Fin I.n) ℚ) (h : OptimalReply (fiber I.d.family I.g r) I.f a) :
      Answer (fiber I.d.family I.g r) I.f a := by
    rcases a with _ | ⟨X,z⟩
    · exact h
    · exact ⟨⟨h.1.1, fun Y hY ↦ h.1.2 Y hY⟩, h.2⟩
  unfold result
  split
  next h =>
    split
    next he =>
      exact aux _ (Flat.correct I (Flat.vanishes he (rep I h) I.d.ring I.submodular) r)
    next => exact aux _ (I.solution_correct r)
  next h =>
    have hn : I.d.build ∅ ∅ = none := ite_eq_right h
    have hm := I.d.build_correct ∅ ∅
    rw [hn] at hm
    have hh : pin I.d.family ∅ ∅ = ∅ := hm
    simp [pin] at hh
    simp [Answer, fiber, hh]

theorem encode {Ω : Type*} {D : Env Ω} {π : Ω → Problem.{0}}
    {a : ∀ u, (π u).G → Reply (Fin (π u).n) ℚ}
    (h : SP D (fun u ↦ (π u).output (a u))) : SP D (fun u ↦ output (π u) (a u)) := by
  refine h.len.vec fun F l hi ↦ ?_
  exact encoded ((h.pull l).get (i := fun i ↦ i.2) hi)

theorem program : SP Problem.env (fun I : Problem.{0} ↦ output I (result I)) := by
  have src : SP Problem.env (fun I : Problem.{0} ↦ I.input) := Run.arg _
  have hd : SP Problem.env (fun I : Problem.{0} ↦ .presentation I.d) := src.fst
  have emp := hd.snd.fst.fst.len.empty
  let C := fun I : Problem.{0} ↦ Flat.ok I ∅
  have test : SP Problem.env (fun I : Problem.{0} ↦ .bit (decide (C I))) :=
    hd.inhabited emp emp
  apply test.branch
  · let D := Problem.env.on C
    have l := liftOn Problem.env C
    have ho (u : {I // C I}) : D.oracle u = ⟨u.val.n, fun X ↦ X ∈ u.val.d.family, u.val.f⟩ := rfl
    have ht : SP D (fun u ↦ .table (table u.val)) := (hd.rowTable emp emp).pull l
    have hs : SP D (fun u ↦ .rat (price u.val)) :=
      (ht.scanRows (fun u ↦ rep u.val u.2) (fun u ↦ u.val.d.ring) ho).forget
    apply hs.isZero.branch
    · have k := liftOn D fun u ↦ price u.val = 0
      have hz := (hs.pull k).congr (y := fun _ ↦ .rat 0) (fun u ↦ by rw [u.2])
      have h := Flat.program (k.trans l) hz
      exact (encode (π := fun u ↦ u.1.1) (a := fun u ↦ Flat.answer u.1.1) h).congr
        fun u ↦ by simp only [output, result, ite_eq_left (show Flat.ok u.1.1 ∅ from u.1.2), ite_eq_left u.2]
    · have k := liftOn D fun u ↦ ¬ price u.val = 0
      have val := hs.pull k
      have unit := (val.divQ val fun u ↦ u.2).congr
        (y := fun _ ↦ .rat 1) (fun u ↦ by rw [div_self u.2])
      have h := start Problem.solution_program (k.trans l) unit
      exact (encode (π := fun u ↦ u.1.1) (a := fun u ↦ u.1.1.solution) h).congr
        fun u ↦ by simp only [output, result, ite_eq_left (show Flat.ok u.1.1 ∅ from u.1.2), ite_eq_right u.2]
  · let D := Problem.env.on fun I ↦ ¬ C I
    have l := liftOn Problem.env fun I ↦ ¬ C I
    have count := src.snd.fst.snd.len.pull l
    have empty : SP D (fun u ↦ output u.1 (fun _ ↦ none)) := by
      refine count.vec fun F _ _ ↦ ?_
      refine (Run.zero F).vec ?_
      exact fun _ _ _ ↦ (Run.no _).congr fun i ↦ Fin.elim0 i.2
    exact empty.congr fun u ↦ by simp only [output, result, ite_eq_right (show ¬Flat.ok u.1 ∅ from u.2)]

end GroupOptimization.GroupSFM.Machine.Seed.Labels
