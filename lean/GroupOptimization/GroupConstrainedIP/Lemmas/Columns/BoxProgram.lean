import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Columns.Box

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine

variable {h : ℕ} {Φ : Poly}

private theorem unitEndpoints {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
    {a : ∀ u, Vec ℤ (n u)} (hx : SP E (fun u ↦ .ends (some ∘ a u))) :
    SP E (fun u ↦ .heights (a u)) := by
  refine hx.len.vector fun _ l hi ↦ ?_
  exact ((hx.pull l).get (i := fun i ↦ i.2) hi).snd

theorem sizeProgram : SP (@env h Φ) (fun I ↦ .idx I.size) := by
  have ha : SP (@env h Φ) src := Run.arg _
  exact ((ha.snd.fst.snd.fst.len.add ha.fst.fst).add ha.snd.fst.fst.fst.len).add ha.fst.snd

theorem radiusProgram (d : ℕ) : SP (@env h Φ) (fun I ↦ .idx (I.radius d)) := by
  unfold radius
  induction d with
  | zero => simpa using Run.one (@env h Φ)
  | succ d ih =>
    simp only [pow_succ]
    exact ih.mul (sizeProgram.add (Run.const _ 2))

theorem program (d : ℕ) (hs : ∀ I : Box h Φ, I.W.Short (I.radius d)) :
    ISP (@env h Φ) (fun I ↦ I.output d) := by
  have ha : SP (@env h Φ) src := Run.arg _
  have hl : SP (@env h Φ) (fun I ↦ I.L.input) := ha.snd.fst.fst
  have hm : SP (@env h Φ) (fun I ↦ .integerMatrix I.A) := ha.snd.fst.snd.fst
  have hc : SP (@env h Φ) (fun I ↦ .fractions I.c) := ha.snd.fst.snd.snd.snd.snd
  have hw : SP (@env h Φ) (fun I ↦ .window I.W) :=
    (unitEndpoints ha.snd.snd.fst).both (unitEndpoints ha.snd.snd.snd)
  have tab : ISP (@env h Φ) (fun I ↦ .list .heights (I.positions d)) := by
    refine ISP.windowTable (fun _ ↦ rfl) hl hm hw (radiusProgram d) hc (growth Φ)
      (fun I ↦ I.rank) ?_ hs
    intro I i j
    have := I.magnitude i j
    omega
  refine tab.share (fun _ ↦ rfl) fun D l t ↦ ?_
  have sd : ∀ i, D.oracle i = silent := l.silent (fun _ ↦ rfl)
  refine (t.len.integer sd).vec (x := fun I i ↦ Contribution.output I.L (I.entry
    ((I.positions d).get i))) fun F r hi ↦ ?_
  have sf := r.silent sd
  have hx := (t.pull r).listGet (i := fun i ↦ i.2) hi
  exact (hx.integer sf).pair ((((hm.pull l).pull r).matrixVecZ hx).integer sf |>.pair
    (((hl.pull l).pull r).evaluateZ hx sf))

end GroupOptimization.GroupConstrainedIP.Columns.Box
