import GeneralDeltaIP.Paper6.ArityMembers

/-! # Computing one mask for each possible representative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

theorem masksCode {p : ∀ i, Fin (Number.count (m i) (n i)) → Fin (Number.count (m i) (n i))}
    (ncols : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ classes (p i))) :
    SP E (fun i ↦ Shore.masks (sets (B i) (p i))) := by
  refine data.len.vec fun _ l a ↦ ?_
  have arg := data.pull l
  have nd := ncols.pull l
  have owner := arg.get (i := fun i ↦ i.2) a
  have least := nd.all (R := fun i j ↦
    p i.1 (j.castAdd (links (m i.1))) = p i.1 i.2 → i.2.val ≤ j.val) fun _ t j ↦
      (((arg.pull t).get (i := fun i ↦ i.2.castAdd (links (m i.1.1))) j).eqFin
        (owner.pull t)).imp ((a.pull t).le j)
  refine arg.len.mask fun _ t j ↦ ?_
  have label := (arg.pull t).get (i := fun i ↦ i.2) j
  have first := ((nd.le a).pull t).conj (j.eqFin (a.pull t))
  have second := ((a.lt nd).pull t).conj ((j.lt (nd.pull t)).conj
    ((label.eqFin (owner.pull t)).conj (least.pull t)))
  exact (first.disj second).iff fun _ ↦ (recognized _ _ _ _).symm

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
