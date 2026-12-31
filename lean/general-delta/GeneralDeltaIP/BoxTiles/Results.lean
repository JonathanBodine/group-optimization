import GeneralDeltaIP.BoxBranchSets.Results
import GeneralDeltaIP.BoxModels.Results
import GeneralDeltaIP.BoxTilePartition.Results
import GeneralDeltaIP.BoxRect.Results

/-! # The exterior of a square as one connected apex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem cliqueMinor : CliqueMinor := cliqueMinor_of_branch branchMinor

theorem coneMinor : ConeMinor := coneMinor_of_branch branchMinor

theorem Box.mem_closed {B : Box n d} (h : B.between v) : B.closed v :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

theorem tiles : Tiles := by
  intro E n d m a z B ord safe
  by_cases some : ∃ i, Local a z (tile B i)
  · exact .inl some
  right
  let A : Vertex m → Set (Vertex n) := fun i ↦ {v | (tile B i).closed v}
  let D : Set (Vertex n) := {v | ¬ B.between v}
  obtain ⟨separate,nonempty,inside,step⟩ := tilePartition B
  refine coneMinor a z A D separate nonempty (fun i ↦ (rectangles a z _ ord).1)
    ⟨(0,0),fun h ↦ (Nat.not_lt_zero _) h.1⟩ (rectangles a z _ ord).2
    (fun i ↦ Set.disjoint_left.mpr (fun v h out ↦ out (inside i v h))) ?_ ?_
  · intro e
    obtain ⟨x,hx,y,hy,adj⟩ := step e
    obtain ⟨l,⟨u,v⟩|⟨u,v⟩⟩ := adjacentBridge a z ord x y adj
    · exact ⟨l,.inl ⟨u.symm ▸ hx,v.symm ▸ hy⟩⟩
    exact ⟨l,.inr ⟨u.symm ▸ hy,v.symm ▸ hx⟩⟩
  intro i
  have fail : ¬ Local a z (tile B i) := fun h ↦ some ⟨i,h⟩
  unfold Local at fail
  push Not at fail
  obtain ⟨e,ha|hz,jump⟩ := fail
  · have mem : a e ∈ A i := Box.mem_closed ha
    exact ⟨e,.inl ⟨mem,fun h ↦ jump (safe e (Box.mem_closed (inside _ _ mem))
      (Box.mem_closed h))⟩⟩
  have mem : z e ∈ A i := Box.mem_closed hz
  exact ⟨e,.inr ⟨fun h ↦ jump (safe e (Box.mem_closed h)
    (Box.mem_closed (inside _ _ mem))),mem⟩⟩

end GroupOptimization.GeneralDeltaIP.BoxGrid
