import GeneralDeltaChallenges.SlotAvailable
import GeneralDeltaIP.SlotSchemeCode.Results
import GeneralDeltaIP.SlotRead.Results

/-! # Reading a chart from bounded advice -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset GroupSFM GroupSFM.Machine PathCube PathTest BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {p : ∀ i, Advice (s i) k (m i)} {z : ∀ i, Fin (m i) → Bits (r i)}

private theorem carrierCode (grp : SP E (fun i ↦ points (g i))) (A : Finset (Fin k)) :
    SP E (fun i ↦ .mask (carrier (g i) A)) := by
  have fixed : SP E (fun _ ↦ .mask A) := by
    refine Run.fixedVector fun u ↦ ?_
    cases decide (u ∈ A)
    · exact Run.no E
    · exact Run.yes E
  refine grp.len.mask fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  exact ((fixed.pull l).mem key).iff fun _ ↦ by simp [carrier]

private theorem relCode (grp : SP E (fun i ↦ points (g i)))
    (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) (av : Available E p) :
    SP E (fun i ↦ matrix (Matrix.of (rel (g i) (z i) (p i).base))) := by
  have bases : SP E (fun i ↦ points (p i).base) := Run.fixedVector av.base
  refine grp.len.vec fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  have pos := (bases.pull l).get (i := fun i ↦ g i.1 i.2) key
  exact difference ((mat.pull l).get (i := fun i ↦ i.2) j)
    ((mat.pull l).get (i := fun i ↦ (p i.1).base (g i.1 i.2)) pos)

private theorem kerCode (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) :
    SP E (fun i ↦ grid (ker (z i))) := by
  refine mat.len.vec fun _ l j ↦ ?_
  have a := (mat.pull l).get (i := fun i ↦ i.2) j
  refine (mat.len.pull l).vec fun _ q u ↦ ?_
  have b := (mat.pull (q.trans l)).get (i := fun i ↦ i.2) u
  have d := difference (a.pull q) b
  refine (d.len.all (R := fun i j ↦ ¬ (z i.1.1 i.1.2 - z i.1.1 i.2) j ≠ 0)
    (fun _ t j ↦ ((d.pull t).get (i := fun i ↦ i.2) j).neg)).iff fun i ↦ ?_
  simp [ker,funext_iff,sub_eq_zero]

private theorem readCode (arg : SP E (fun i ↦ input (g i) (T i))) (av : Available E p)
    {B : ∀ i, Finset (Fin (m i))} {R : ∀ i, Fin (m i) → Fin (m i) → Prop}
    (mask : SP E (fun i ↦ .mask (B i))) (rel : SP E (fun i ↦ grid (R i))) (u : Fin k) :
    SP E (fun i ↦ .idx (((p i).hint u).read (g i) (T i) (B i) (R i)).val) := by
  have a := (arg.snd.snd.snd.fst.get (i := fun i ↦ ((p i).hint u).ref) (av.ref u)).snd.snd
  have b := (arg.snd.snd.snd.snd.get (i := fun i ↦ ((p i).hint u).ref) (av.ref u)).snd.snd
  have chosen : SP E (fun i ↦ matrix (Matrix.of
      (T i ((p i).hint u).ref ((p i).hint u).side).z)) := by
    refine ((av.side u).holds.ite b a).congr fun i ↦ ?_
    cases ((p i).hint u).side <;> simp
  have contacts := contactsCode (p := fun i ↦ ((p i).hint u).pairs)
    arg.snd.snd.fst chosen (av.meet u) (av.left u) (av.right u)
  have alt := copiesCode mask rel contacts (av.guess u)
  refine ((av.fixed u).holds.ite (av.guess u) alt).congr fun i ↦ ?_
  simp only [Hint.read]
  split <;> rfl

private theorem originCode (arg : SP E (fun i ↦ input (g i) (T i))) (av : Available E p)
    (mat : SP E (fun i ↦ matrix (Matrix.of (z i)))) (A : Finset (Fin k)) :
    SP E (fun i ↦ points ((p i).origin (g i) (T i) A (z i))) := by
  have grp := arg.snd.snd.fst
  have mask := carrierCode grp A
  have eq := kerCode (relCode grp mat av)
  have reads := Run.fixedVector (readCode arg av mask eq)
  refine grp.len.vec fun _ l j ↦ ?_
  have key := (grp.pull l).get (i := fun i ↦ i.2) j
  have pos := (reads.pull l).get (i := fun i ↦ g i.1 i.2) key
  refine (((mask.pull l).mem j).ite j pos).congr fun i ↦ ?_
  simp only [carrier,mem_filter,mem_univ,true_and,Advice.origin]
  split <;> rfl

theorem chartCode : ChartCode := by
  intro Ω E s r n m k g T p j z arg av idx mat A
  have grp := arg.snd.snd.fst
  have size := arg.snd.fst.fst
  have names : SP E (fun i ↦ points (fun _ : Fin (m i) ↦ g i (p i).o)) :=
    grp.len.vec fun _ l _ ↦ (grp.get (i := fun i ↦ (p i).o) av.origin).pull l
  by_cases empty : A = ∅
  · have zero : SP E (fun i ↦ matrix (Matrix.of (0 : Fin (m i) → Bits (r i)))) :=
      grp.len.vec fun _ l _ ↦ (size.pull l).vec fun F _ _ ↦ (Run.no F).congr fun _ ↦ by simp
    simp only [Advice.chart,ite_eq_left empty]
    exact names.both zero
  have lone := linksCode (h := fun i ↦ (p i).ties) size grp mat
    av.cls av.root av.used av.first av.last
  have orig := originCode arg av mat A
  have rows := relCode grp mat av
  have computed : SP E (fun i ↦ matrix (Matrix.of
      (rel (g i) (z i) (p i).base ∘ (p i).origin (g i) (T i) A (z i)))) := by
    refine grp.len.vec fun _ l x ↦ ?_
    have src := (orig.pull l).get (i := fun i ↦ i.2) x
    exact (rows.pull l).get (i := fun i ↦ (p i.1).origin (g i.1) (T i.1) A (z i.1) i.2) src
  refine ((idx.eqFin av.lone).ite lone (names.both computed)).congr fun i ↦ ?_
  simp only [Advice.chart,ite_eq_right empty]
  split <;> rfl

end GroupOptimization.GeneralDeltaIP.PathSlots
