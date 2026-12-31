import GeneralDeltaIP.RegularEncoding.Basic
import GroupOptimization.Minimization.BatchProgram

/-! # Computing the presentation and the expansion relation row by row -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine BinaryCode RelationMatrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n p : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {F : ∀ i, Box (n i) (p i)}
    {x : ∀ i, Fin (n i) → ZMod 2} {y : ∀ i, Fin (p i) → ZMod 2}

private theorem appendCode (hx : SP E (fun i ↦ vector (x i)))
    (hy : SP E (fun i ↦ vector (y i))) : SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) hx hy

private theorem outsideCode (mask : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .mask (S i)ᶜ) :=
  mask.len.mask fun _ l j ↦ ((mask.pull l).mem j).neg.iff fun _ ↦ Finset.mem_compl.symm

private theorem keepCode (mask : SP E (fun i ↦ .mask (S i)))
    (hx : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (keepOn (S i) (x i))) := by
  refine mask.len.vec fun _ l j ↦ ?_
  have bit := (hx.pull l).get (i := fun i ↦ i.2) j
  refine (((mask.pull l).mem j).conj bit).iff fun i ↦ ?_
  simp [keepOn,PathCube.keep]

private theorem sendCode (mask : SP E (fun i ↦ .mask (S i)))
    (cols : SP E (fun i ↦ .idx (p i))) (mat : SP E (fun i ↦ matrix (F i)))
    (hx : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (send (S i) (F i) (x i))) := by
  have comp := outsideCode mask
  have ids := comp.orderedIndices (r := fun i ↦ (S i)ᶜ.card) fun _ ↦ rfl
  have rest : SP E (fun i ↦ vector (x i ∘ (S i)ᶜ.orderEmbOfFin rfl)) := by
    refine comp.card.vec fun _ l j ↦ ?_
    have idx := (ids.pull l).get (i := fun i ↦ i.2) j
    exact (hx.pull l).get (i := fun i ↦ (S i.1)ᶜ.orderEmbOfFin rfl i.2) idx
  exact appendCode rest (imageCode mat cols (keepCode mask hx))

theorem forwardCode : ForwardCode := by
  intro Ω E n p A S F arg mask cols mat
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦ send (S i) (F i) (A i j))
    ((outsideCode mask).card.add cols) ?_
  refine arg.snd.fst.vec fun _ l j ↦ ?_
  exact sendCode (mask.pull l) (cols.pull l) (mat.pull l)
    ((arg.snd.snd.pull l).get (i := fun i ↦ i.2) j)

theorem graphLinkCode : GraphLinkCode := by
  intro Ω E n p A S F arg mask cols mat
  have dim := arg.snd.fst
  have domain := combineCode (shoreCode arg.snd.snd mask).1
    (shoreCode (identityCode dim) (outsideCode mask)).1
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦
    pairMaps LinearMap.id (send (S i) (F i)) (domainRows (A i) (S i) j))
    (dim.add ((outsideCode mask).card.add cols)) ?_
  refine dim.vec fun _ l j ↦ ?_
  have row := (domain.pull l).get (i := fun i ↦ i.2) j
  exact appendCode row (sendCode (mask.pull l) (cols.pull l) (mat.pull l) row)

theorem extendedCode : ExtendedCode := by
  intro Ω E n p A S F arg mask cols mat
  refine tableCode (A := fun i ↦ Matrix.of fun j ↦
    pairMaps (keepOn (S i)) (signal (S i) (F i)) (A i j)) (arg.snd.fst.add cols) ?_
  refine arg.snd.fst.vec fun _ l j ↦ ?_
  have row := keepCode (mask.pull l) ((arg.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  exact appendCode row (imageCode (mat.pull l) (cols.pull l) row)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
