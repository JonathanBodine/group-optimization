import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.Issued

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center
universe v
variable {Ω : Type v} {E : Env Ω} {I : Ω → Data} {t : Ω → Bool}
  {x d : ∀ i, Vec ℤ (I i).n} {X Y : Ω → Value} {r z : Ω → ℤ} {a : Ω → Option ℤ}

theorem lowerClip (ha : SP E (fun u ↦ .endpoint (a u)))
    (hr : SP E (fun u ↦ .rat (r u))) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .endpoint (some (max (-r u) ((a u).elim (-r u) fun v ↦ v - z u)))) := by
  have h := ha.fst.holds.iteQ (ha.snd.subQ hz) hr.negQ
  refine (Run.yes E).both ((hr.negQ.maxQ h).congr fun u ↦ ?_)
  cases he : a u <;> simp

theorem upperClip (ha : SP E (fun u ↦ .endpoint (a u)))
    (hr : SP E (fun u ↦ .rat (r u))) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .endpoint (some (min (r u) ((a u).elim (r u) fun v ↦ v - z u)))) := by
  have h := ha.fst.holds.iteQ (ha.snd.subQ hz) hr
  refine (Run.yes E).both ((hr.minQ h).congr fun u ↦ ?_)
  cases he : a u <;> simp


theorem packageCode (h : SP E (fun i ↦ (I i).input)) (ht : SP E (fun i ↦ .bit (t i)))
    (hx : SP E (fun i ↦ .integerVector (x i))) (hd : SP E (fun i ↦ .integerVector (d i)))
    (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ query (I i) (t i) (x i) (d i)) := by
  have hl : SP E (fun i ↦ (I i).L.input) := h.fst
  have hr : SP E (fun i ↦ .rat (Instance.radius (I i).L.G)) := by
    refine (hl.fst.len.sub (Run.one E)).castQ.congr fun i ↦ ?_
    have hm : Fintype.card (I i).L.G = (I i).L.m :=
      (Fintype.card_congr (I i).L.e.symm).trans (Fintype.card_fin _)
    simp [Instance.radius,hm]
  have u := h.snd.snd.snd
  have first : SP E (fun i ↦ .ends (shifted (I i) (t i) (x i)).sys.lower) := by
    refine hx.len.vec fun D l hi ↦ ?_
    exact lowerClip ((u.fst.pull l).get (i := fun i ↦ i.2) hi) (hr.pull l) ((hx.pull l).entry hi)
  have last : SP E (fun i ↦ .ends (shifted (I i) (t i) (x i)).sys.upper) := by
    refine hx.len.vec fun D l hi ↦ ?_
    exact upperClip ((u.snd.fst.pull l).get (i := fun i ↦ i.2) hi) (hr.pull l) ((hx.pull l).entry hi)
  have zero : SP E (fun i ↦ .fractions (whole (0 : Vec ℤ (I i).n))) := by
    refine (zeroProgram hx.len).both (hx.len.vector fun D _ _ ↦ ?_)
    exact (Run.oneQ D).congr fun _ ↦ by simp [whole]
  have price : SP E (fun i ↦ .fractions (cost (I i).c (t i))) :=
    (ht.holds.ite u.snd.snd zero).congr fun i ↦ by simp [cost,apply_ite Value.fractions]
  have data := h.snd.fst.both ((zeroProgram h.snd.snd.fst.len).both (first.both (last.both price)))
  have mem := ht.both (hx.both hd)
  refine (hl.evaluateZ (x := x) hx hs).share hs fun D l g ↦ ?_
  have a := (hl.labellingGroup.pull l).groupSub (hl.snd.snd.pull l) g
  have labs := (hl.fst.pull l).both ((hl.snd.fst.pull l).both a)
  exact ((mem.pull l).both (labs.both (data.pull l))).integer (l.silent hs)

theorem rawCode (_ok : LPCorrect s) (prog : LPProgram.{v} s)
    (h : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ raw s (I i)) := by
  have a := h.snd
  obtain ⟨mat,b⟩ := Intervals.systemCode (M := fun i ↦ (I i).sys.T) (B := fun i ↦ (I i).sys.b)
    (L := fun i ↦ (I i).sys.lower) (U := fun i ↦ (I i).sys.upper) a.fst a.snd.fst
      a.snd.snd.fst a.snd.snd.snd.fst
  let f := fun i ↦ target (I i).problem
  have v : SP E (fun i ↦ .fractions (whole (f i))) := by
    refine b.both (b.len.vector fun D _ _ ↦ ?_)
    exact (Run.oneQ D).congr fun _ ↦ by simp [whole]
  have c := a.snd.snd.snd.snd
  have t : SP E (fun i ↦ .fractions (opposite (I i).c)) :=
    (negProgram (b := fun i ↦ (I i).c.num) c.fst).both c.snd
  exact resultProgram prog mat v t

end GroupOptimization.GroupConstrainedIP.Displacement
