import GeneralDeltaChallenges.FabricPins
import GeneralDeltaIP.FabricPort.Results
import GeneralDeltaIP.BagPacking.Local
import GeneralDeltaIP.PortTree.Wings

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k}

private theorem pasteHub (H : Hub S) (p : Bool) (y : Local S H.u)
    (hy : y ∈ bag S p H.u) (matchesAt : ∀ j, S.incident H.u j →
      ∃ x ∈ joined S p, endWord S H.u j x = raw (S.slot H.u j) y) :
    ∃ x ∈ joined S p, atNode S H.u x = y := by
  choose w hw matchAt using matchesAt
  let f (v : Fin b) : Local S v :=
    if h : v = H.u then h.symm ▸ y else atNode S v (w _ (H.edge_spec h).1)
  let x : Words S := fun s ↦ f s.1 s.2
  have center : atNode S H.u x = y := by
    change f H.u = y
    simp [f]
  have side {j v} (inc : S.incident H.u j) (mem : v ∈ wing S H.u j) :
      atNode S v x = atNode S v (w j inc) := by
    have ne : v ≠ H.u := fun eq ↦ H.no_center inc (eq ▸ mem)
    change f v = _
    unfold f
    rw [dite_eq_right ne]
    obtain rfl := H.edge_eq ne inc mem
    rfl
  refine ⟨x,mem_joined.mpr ⟨?_,?_⟩,center⟩
  · intro v
    by_cases eq : v = H.u
    · rw [eq,center]
      exact hy
    obtain ⟨inc,mem⟩ := H.edge_spec eq
    rw [side inc mem]
    exact (mem_joined.mp (hw _ inc)).1 v
  intro l
  by_cases inc : S.incident H.u l
  · have same (v) (h : S.incident v l) : endWord S v l x = endWord S v l (w l inc) := by
      by_cases eq : v = H.u
      · subst v
        rw [matchAt l inc]
        exact congrArg (raw _) center
      obtain ⟨z,hz,hz'⟩ := H.other inc
      have off : z ≠ H.u := fun e ↦ H.no_center inc (e ▸ hz)
      have vz : v = z := by
        rcases h with h|h <;> rcases hz' with g|g <;> rcases inc with e|e <;> grind
      subst v
      exact congrArg (raw _) (side inc hz)
    rw [same _ (.inl rfl),same _ (.inr rfl)]
    exact (mem_joined.mp (hw _ inc)).2 l
  have ne : S.tree.parent l ≠ H.u := fun e ↦ inc (.inl e)
  obtain ⟨j,⟨hj,par⟩,_⟩ := H.unique ne
  have child := (H.cut (show j ≠ l from fun e ↦ inc (e ▸ hj))).mp par
  simp only [endWord,LinearMap.comp_apply,side hj par,side hj child]
  exact (mem_joined.mp (hw _ hj)).2 l

theorem paste : Paste := by
  intro n b k S valid p u
  obtain ⟨owner,own⟩ := exists_home valid
  exact pasteHub ⟨u,owner,∅,∅,valid,own,by simp⟩ p

private theorem raw_of_sensor {e : ℕ} (s : Slot e) (w y : Fin e → Bin)
    (eq : sensor s false w = sensor s false y) : raw s w = raw s y := by
  cases s with
  | empty => rfl
  | triple => exact eq
  | single i =>
    have h : w i = y i := congrFun eq 0
    funext r
    fin_cases r
    · exact h
    · rfl
    · rfl

theorem extendLocalOf (lift : LiftCycle) : ExtendLocal := by
  intro n b k S valid tree p u y hy zero
  cases p
  · apply paste valid false u y hy
    intro j inc
    let T := (joined S false).map (port S false u j)
    have ev : ∀ t ∈ T, PortChart.even t := by
      rintro _ ⟨x,hx,rfl⟩
      exact even valid false u j _ ((mem_joined.mp hx).1 u)
    have hit : sensor (S.slot u j) false y ∈ T :=
      pin T ev _ (even valid false u j y hy)
        (fun i h ↦ zero j inc i fun x hx ↦ h _ ⟨x,hx,rfl⟩)
    obtain ⟨x,hx,eq⟩ := hit
    exact ⟨x,hx,raw_of_sensor _ (atNode S u x) _ eq⟩
  exact lift tree u y hy

end GroupOptimization.GeneralDeltaIP.Fabric
