import TrimodularIP.BitCode.Digits
import TrimodularIP.Adaptive.Divide

/-!
# Timed access to an arbitrary leaf at variable depth
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {A : Ω → Node} {x : Ω → Value} {k d : Ω → ℕ}

theorem nextCode {E : Env Ω}
    (h : SP E (fun i ↦ register (k i,A i))) :
    SP E (fun i ↦ register (next (k i,A i))) := by
  let j := fun i ↦ (⟨k i % (A i).count,Nat.mod_lt _ (A i).count_pos⟩ : Fin (A i).count)
  have p := divideCode h.fst h.snd.snd.len
  exact p.fst.both (childCode (A := A) (a := j) h.snd p.snd)

theorem walkCode (hc : Binary x (fun i ↦ .idx (d i)))
    (hi : Binary x (fun i ↦ register (k i,A i))) :
    Binary x (fun i ↦ ((A i).walk (k i) (d i)).2.source) := by
  let v := fun i l ↦ register ((A i).walk (k i) l)
  suffices h : Binary x (fun i ↦ v i (d i)) from h.snd
  refine Binary.loop (v := v) hc hi ?_ ?_
  · exact (hi.sized.pull (Sigma.fst : Steps d → Ω)).mono fun i ↦ (A i.1).storage _ _
  let p := fun i : Steps d ↦ (A i.1).walk (k i.1) i.2.val
  have h := Binary.arg (fun i : Steps d ↦ x i.1)
    (fun i ↦ .pair (.idx i.2.val) (register (p i)))
  refine Binary.map h.snd.snd.snd.fst.fst h.snd.snd fun _ r ↦ ?_
  exact (nextCode (k := fun i ↦ (p i).1) (A := fun i ↦ (p i).2) r).congr
    fun i ↦ congrArg register ((A i.1).walk_step _ _).symm

end GroupOptimization.TrimodularIP.Nearby.Node
