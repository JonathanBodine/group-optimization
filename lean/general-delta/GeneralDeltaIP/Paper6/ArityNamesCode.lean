import GeneralDeltaIP.Paper6.ArityRename
import GeneralDeltaIP.Paper6.PotentialEndpoints

/-! # Computing the list of all ordered anchor labels -/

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

theorem join {a : ∀ i, Fin (m i+n i) → Value}
    (l : SP E (fun i ↦ .vec (m i) fun j ↦ a i (j.castAdd (n i))))
    (r : SP E (fun i ↦ .vec (n i) fun j ↦ a i (Fin.natAdd (m i) j))) :
    SP E (fun i ↦ .vec (m i + n i) (a i)) := by
  refine (l.appendArray r).congr fun i ↦ congrArg (Value.vec _) ?_
  ext j
  cases j using Fin.addCases <;> simp

theorem pairsCode (d : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .mask (Number.pairs (m i))) := by
  have t := d.add (Run.one E)
  refine (t.mul t).mask fun _ l j ↦ ?_
  obtain ⟨a,b⟩ := Potential.pairParts (v := fun i ↦ i.2) (t.pull l) (t.pull l) j
  exact (a.lt b).iff fun i ↦ by simp [Number.pairs,Fin.lt_def]

theorem endsCode {j : ∀ i, Fin (links (m i))} (d : SP E (fun i ↦ .idx (m i)))
    (pos : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (Number.tail (m i) (j i)).val) ∧
    SP E (fun i ↦ .idx (Number.head (m i) (j i)).val) := by
  have t := d.add (Run.one E)
  have ar := pairsCode d
  have ids := ar.orderedIndices (r := fun i ↦ links (m i)) fun _ ↦ rfl
  have number := ids.get (i := j) pos
  have rew : SP E (fun i ↦ .idx (finProdFinEquiv
      (Number.tail (m i) (j i), Number.head (m i) (j i))).val) := by
    exact number.congr fun i ↦ by rw [Number.endpoints]
  obtain ⟨a,b⟩ := Potential.pairParts
    (v := fun i ↦ finProdFinEquiv (Number.tail (m i) (j i), Number.head (m i) (j i))) t t rew
  simp only [Equiv.symm_apply_apply] at a b
  exact ⟨a,b⟩

theorem anchorCode (d : SP E (fun i ↦ .idx (m i))) (a : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .mask (Number.K (m i) (n i))) := by
  refine (a.add (pairsCode d).card).mask fun _ l j ↦ ?_
  exact ((a.pull l).le j).iff fun i ↦ by simp [Number.K]

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
