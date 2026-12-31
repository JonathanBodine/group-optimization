import GeneralDeltaChallenges.FabricPort
import GeneralDeltaIP.FabricForest.Results
import GeneralDeltaIP.DisplayOrder.Separate
import GeneralDeltaIP.DisplayOrient.Results

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k e : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
    {u : Fin b} {j : Fin k} {x : Words S}

private theorem flat_sensor (s : Slot e) (p : Bool) (y : Fin e → Bin)
    (hz : sensor s p y = 0) :
    (∀ i, marker y s i = marker y s 2) ∧ (p = false → marker y s = 0) := by
  cases s with
  | empty => exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  | single i =>
    have zero : y i = 0 := congrFun hz 0
    have z : marker y (.single i) = 0 := by
      funext l
      fin_cases l <;> simp [marker,zero]
    rw [z]
    exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  | triple f =>
    cases p with
    | false =>
      have z : marker y (.triple f) = 0 := hz
      rw [z]
      exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
    | true =>
      refine ⟨?_,by simp⟩
      have a : y (f 0) + y (f 2) = 0 := congrFun hz 1
      have b : y (f 1) + y (f 2) = 0 := congrFun hz 2
      have same : ∀ a b : Bin, a + b = 0 → a = b := by decide
      intro i
      fin_cases i
      · exact same _ _ a
      · exact same _ _ b
      rfl

private theorem row_restrict (v : S.Valid) (own : Owns S home)
    (hx : x ∈ joined S false) (hz : endWord S (S.tree.parent j) j x = 0) :
    (↑(branch S home j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈
      copies (joined S false) (location v.toPlacement) := by
  obtain ⟨bags,matchAll⟩ := mem_joined.mp hx
  let y : Words S := fun a ↦ if a.1 ∈ S.tree.branch j then x a else 0
  have node (w : Fin b) : atNode S w y =
      if w ∈ S.tree.branch j then atNode S w x else 0 := by
    split
    · next h => exact funext fun _ ↦ ite_eq_left h
    · next h => exact funext fun _ ↦ ite_eq_right h
  refine ⟨y,mem_joined.mpr ⟨?_,?_⟩,?_⟩
  · intro w
    rw [node]
    split
    · exact bags w
    exact (bag S false w).zero_mem
  · intro l
    have endval (w : Fin b) : endWord S w l y =
        if w ∈ S.tree.branch j then endWord S w l x else 0 := by
      simp only [endWord,LinearMap.comp_apply,node]
      split <;> simp
    rw [endval,endval,← matchAll l]
    by_cases eq : j = l
    · subst l
      simp [hz]
    simp only [S.tree.cut j l eq]
  funext a
  simp [read_apply,y,Set.indicator,branch,home_location v.toPlacement own]

theorem separate : Separate := by
  intro n b k S home u j p W v own inc shown x hx hz
  have z : sensor (S.slot u j) p (atNode S u x) = 0 := hz
  have fact := flat_sensor _ _ _ z
  have agree : endWord S (S.tree.parent j) j x = marker (atNode S u x) (S.slot u j) := by
    rcases inc with rfl|rfl
    · rfl
    exact (mem_joined.mp hx).2 j
  let w := x ∘ location v.toPlacement
  have kept : (↑(branch S home j) : Set (Fin n)).indicator w ∈ W := by
    rw [← shown v.toPlacement]
    cases p with
    | false => exact row_restrict v own hx (agree.trans (fact.2 rfl))
    | true =>
      rw [kernel_projection]
      have words := mem_joined.mp hx
      have tr : Traces S w (fun l ↦ endWord S (S.tree.parent l) l x) := by
        intro a
        refine ⟨atNode S a x,(cycles_spec ..).mp (words.1 a),?_,?_⟩
        · intro m i hi
          exact congrArg x (location_eq v.toPlacement hi).symm
        intro l hl
        rcases hl with rfl|rfl
        · rfl
        exact (words.2 l).symm
      exact tr.restrict v own j (fun i ↦ by rw [agree]; exact fact.1 i)
  rcases inc with rfl|rfl
  · rwa [shore_parent]
  rw [shore_child,coe_compl]
  have all : w ∈ W := by
    rw [← shown v.toPlacement]
    exact ⟨x,hx,rfl⟩
  let X : Set (Fin n) := ↑(branch S home j)
  have eq : Xᶜ.indicator w = w - X.indicator w := by
    funext a
    by_cases h : a ∈ X <;> simp [h]
  exact eq.symm ▸ W.sub_mem all kept

end GroupOptimization.GeneralDeltaIP.Fabric
