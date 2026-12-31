import GeneralDeltaChallenges.Fabric
import GeneralDeltaIP.Triangular.Pairing

/-! # Locations, local words and marker agreement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}
variable {x : Words S} {p : Bool} {J : Finset (Fin k)}

theorem mem_tied : x ∈ tied S J ↔ ∀ j ∈ J,
    endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x := by
  simp only [tied,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

theorem mem_bags : x ∈ allBags S p ↔ ∀ u, atNode S u x ∈ bag S p u := by
  simp only [allBags,Submodule.mem_iInf,Submodule.mem_comap]

theorem mem_lanes : x ∈ lanes S p J ↔ (∀ u, atNode S u x ∈ bag S p u) ∧
    ∀ j ∈ J, endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x :=
  and_congr mem_bags mem_tied

theorem mem_joined : x ∈ joined S p ↔ (∀ u, atNode S u x ∈ bag S p u) ∧
    ∀ j, endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j x := by
  simp [joined,mem_lanes]

theorem location_eq (h : S.Placement) {a : Fin n} {i : Fin (S.cols u)}
    (eq : S.pos u a = some i) : location h a = ⟨u,i⟩ := by
  have same := (h.owns a).unique (show (S.pos u a).isSome by simp [eq])
    (h.owns a).choose_spec.1
  subst u
  have e : (S.pos _ a).get (h.owns a).choose_spec.1 = i :=
    Option.some.inj ((Option.some_get _).trans eq)
  exact congrArg (fun j ↦ (⟨(h.owns a).choose,j⟩ : Site S)) e

theorem name_location (h : S.Placement) (a : Fin n) :
    S.name (location h a).1 (location h a).2 = some a :=
  (h.inverse ..).mpr (Option.some_get _).symm

theorem location_injective (h : S.Placement) : Injective (location h) := by
  intro a b eq
  have val := name_location h a
  rw [eq,name_location] at val
  exact (Option.some.inj val).symm

theorem home_location (h : S.Placement) (own : Owns S home) (a : Fin n) :
    home a = (location h a).1 := (own a _).mp (h.owns a).choose_spec.1

end GroupOptimization.GeneralDeltaIP.Fabric
