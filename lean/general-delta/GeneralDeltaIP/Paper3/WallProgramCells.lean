import GeneralDeltaIP.Paper3.WallProgramBuild

/-! # Compiling the installation scans -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


open Grid Interior Subdivision

namespace Input

variable {G : Host} {n r h : ℕ}

section
variable {Ω : Type} {E : Env Ω} {G : Ω → Host} {n r h m v : Ω → ℕ}
    {wall : Ω → Bool} {p : ∀ i, Vertex (m i)} {z : ∀ i, Fin (v i)}


theorem cellCode {x : Ω → ℕ × ℕ} (w : SP E fun i ↦ .bit (wall i))
    (j : SP E fun i ↦ .idx (p i).1.val) (k : SP E fun i ↦ .idx (p i).2.val)
    (xy : SP E fun i ↦ .pair (.idx (x i).1) (.idx (x i).2)) :
    SP E fun i ↦ .bit (decide (cell (wall i) (p i) (x i))) := by
  have two := Run.const E 2
  have a := (two.mul j).add two
  have left := (xy.fst.eq a).disj (xy.fst.eq (a.add (Run.one E)))
  have high := xy.snd.eq (k.add two)
  have grid := (xy.fst.eq j).conj (xy.snd.eq k)
  exact ((w.holds.conj (left.conj high)).disj (w.holds.neg.conj grid)).iff fun i ↦ by
    cases t : wall i <;> simp [cell]

theorem incidentCode {u : ∀ i, Row (v i)} (w : SP E fun i ↦ .bit (wall i))
    (j : SP E fun i ↦ .idx (p i).1.val) (k : SP E fun i ↦ .idx (p i).2.val)
    (a : SP E fun i ↦ .idx (z i).val) (row : SP E fun i ↦ (u i).data) :
    SP E fun i ↦ .bit (decide (incident (wall i) (p i) (z i) (u i))) := by
  have s := cellCode (p := p) (x := fun i ↦ (u i).start) w j k row.snd.fst
  have t := cellCode (p := p) (x := fun i ↦ (u i).stop) w j k row.snd.snd
  have same := row.fst.snd.fst.eq row.fst.snd.snd
  have dest := (same.conj t).disj (same.neg.conj s)
  exact (((row.fst.fst.fst.eqFin a).conj s).disj ((row.fst.fst.snd.eqFin a).conj dest)).iff
    fun i ↦ by unfold incident; split <;> simp_all

theorem bagCode {L : ∀ i, ListData (G i) (n i)} (d : SP E fun i ↦ .idx (G i).v)
    (j : SP E fun i ↦ .idx (p i).1.val) (k : SP E fun i ↦ .idx (p i).2.val)
    (l : SP E fun i ↦ (L i).data) :
    SP E fun i ↦ .mask ((L i).bag (p i)).toFinset := by
  refine d.mask fun _ t z ↦ ?_
  refine (((l.snd.snd.len).pull t).any (R := fun i e ↦
    incident (L i.1).wall (p i.1) i.2 ((L i.1).rows e)) ?_).iff fun _ ↦ by rw [Set.mem_toFinset]; rfl
  intro D u e
  have item := (l.snd.snd.pull (u.trans t)).get (i := fun i ↦ i.2) e
  exact incidentCode (E := D) (p := fun i ↦ p i.1.1) (z := fun i ↦ i.1.2)
    (u := fun i ↦ (L i.1.1).rows i.2) (l.fst.pull (u.trans t)) (j.pull (u.trans t))
    (k.pull (u.trans t)) (z.pull u) item

theorem initialCode (D B : ℕ) {P : ∀ i, Chart (G i) (r i) (n i)}
    (fit : ∀ i, factor D B * (G i).t ≤ r i)
    (g : SP E fun i ↦ (G i).data) (a : SP E fun i ↦ (P i).list.data) :
    SP E fun i ↦ (initialNode D B (P i) (fit i)).data := by
  have d := ((Run.const E (18^(2*D+2*B))).mul ((Run.const E 4).mul g.fst.snd)).add (Run.one E)
  refine g.both (a.snd.fst.both (d.vec fun _ l x ↦ (d.pull l).vec fun F t y ↦ ?_))
  exact bagCode (E := F) (p := fun i ↦ (i.1.2,i.2)) (L := fun i ↦ (P i.1.1).list)
    (g.fst.fst.pull (t.trans l)) (x.pull t) y (a.pull (t.trans l))

end

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
