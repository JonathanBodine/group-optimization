import TrimodularIP.BitCode.DigitsCode

/-!
# All leaves in a single tabulation
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (A : Node)

def total := A.count ^ A.I.K

def padded := Value.pair A.source (budget A.I.m A.I.K)

def leafAt (j : Fin A.total) := (A.walk j.val A.I.K).2

theorem argPadded : Binary padded padded := Certificates.Act.arg _ rfl

theorem seedPadded : Binary padded (fun _ ↦ Seed.seed true) := argPadded.fst.fst.fst

theorem access :
    Binary (fun i : Steps total ↦ .pair i.1.padded (.idx i.2.val))
      (fun i ↦ (i.1.leafAt i.2).source) := by
  have r := Binary.arg (fun i : Steps total ↦ i.1.padded) (fun i ↦ .idx i.2.val)
  exact walkCode (A := fun i : Steps total ↦ i.1) (k := fun i ↦ i.2.val)
    (d := fun i ↦ i.1.I.K) r.fst.snd.fst (r.snd.pair r.fst.fst)

theorem liftFound (j : Fin A.total) {v : Value} (h : (A.leafAt j).I.found v) :
    A.reply A.I.K v := by
  apply Or.inl
  rwa [leafAt,A.same] at h

theorem batch {v : ∀ a, Fin (total a) → Value}
    (h : Binary padded (fun a ↦ .vec a.total (v a)))
    (hv : ∀ (a : Node) (j : Fin a.total), (a.leafAt j).reply 0 (v a j)) :
    Procedure padded (fun a ↦ a.reply a.I.K) := by
  choose b z e yes no using fun a j ↦ shape (hv a j)
  have h' : Binary padded (fun a ↦ pack (b a) (z a)) :=
    h.congr fun a ↦ congrArg (Value.vec _) (funext (e a))
  let C := fun a ↦ ∃ j, b a j = true
  have test : Binary padded (fun a ↦ .bit (decide (C a))) :=
    Binary.map seedPadded h' fun _ r ↦ anyCode r
  refine Procedure.branch test ?_ ?_
  · let S := {a // C a}
    have hx (i : S) : ∃ j, b i.1 j = true := i.2
    have chooseV : Binary (fun i : S ↦ i.1.padded)
        (fun i ↦ v i.1 (pick (hx i))) :=
      Binary.map (seedPadded.pull Subtype.val) (h'.pull Subtype.val)
        fun _ r ↦ (pickCode r hx).congr fun i ↦ (e i.1 _).symm
    exact chooseV.result fun i ↦ i.1.liftFound _ (yes i.1 _ (pick_spec (hx i)))
  have miss := argPadded.fst.seq (missCode (A := id))
  exact (miss.pull (Subtype.val (p := fun a ↦ ¬ C a))).result fun i ↦
    i.1.every _ fun j ↦ no i.1 j (Bool.eq_false_iff.mpr (fun he ↦ i.property ⟨j,he⟩))

/-- One common program reads the depth at runtime. The width and time
bound uses the explicit leaf count in the input. -/
theorem dynamic : Procedure padded (fun a ↦ a.reply a.I.K) := by
  have h := (leaf (fun i : Steps total ↦ i.1.leafAt i.2)).pre access
  obtain ⟨v,hv,ok⟩ := Procedure.tab (n := total)
    (p := fun a j ↦ (a.leafAt j).reply 0) argPadded.snd.snd h
  exact batch hv ok

end GroupOptimization.TrimodularIP.Nearby.Node
