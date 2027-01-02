import TrimodularIP.BitCode.Collect

/-!
# A fixed-depth composition of binary-time searches
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {E : Env Ω} {A : Ω → Node}

theorem childCode {a : ∀ i, Fin (A i).count}
    (h : SP E (fun i ↦ (A i).source)) (ha : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ ((A i).child (a i)).source) := by
  have hc : SP E (fun i ↦ .mask ((A i).extend (a i))) := by
    refine h.snd.len.vec fun _ l hi ↦ ?_
    have old := (h.snd.pull l).get (i := fun i ↦ i.2) hi
    exact (old.disj (hi.eq (ha.pull l))).iff fun i ↦ by simp [extend]
  exact h.fst.both hc

theorem buildChildren (A : Ω → Node) :
    Binary (fun i : Steps (fun i ↦ (A i).count) ↦ .pair (A i.1).source (.idx i.2.val))
      (fun i ↦ ((A i.1).child i.2).source) := by
  let n := fun i ↦ (A i).count
  have h := Binary.arg (fun i : Steps n ↦ (A i.1).source) (fun i ↦ .idx i.2.val)
  exact Binary.map h.fst.fst.fst h fun _ r ↦
    childCode (A := fun i : Steps n ↦ A i.1) (a := fun i ↦ i.2) r.fst r.snd

theorem countCode (A : Ω → Node) :
    Binary (fun i ↦ (A i).source) (fun i ↦ .idx (A i).count) :=
  Binary.map (seed (A := A)) arg fun D a ↦ a.snd.len.add (Run.one D)

/-- The depth is fixed, independently of the input. Each node has m+1
children, including a branch that adds no exception. Consequently this
tabulation has exactly (m+1)^d leaves, as in trial_count. -/
theorem tree (d : ℕ) (A : Ω → Node) :
    Procedure (fun i ↦ (A i).source) (fun i ↦ (A i).reply d) := by
  induction d generalizing Ω with
  | zero => exact leaf A
  | succ d ih =>
    let n := fun i ↦ (A i).count
    let B := fun i : Steps n ↦ (A i.1).child i.2
    have hr := (ih B).pre (buildChildren A)
    obtain ⟨v,hv,he⟩ := Procedure.tab
      (p := fun i j ↦ ((A i).child j).reply d) (countCode A) hr
    exact collect hv he

end GroupOptimization.TrimodularIP.Nearby.Node
