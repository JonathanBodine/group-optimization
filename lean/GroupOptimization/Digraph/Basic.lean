module

public import GroupOptimization.Statements.DirectedPaths
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

public section

namespace GroupOptimization.DirectedPaths

variable {V : Type*}

/-- Rank the reachable sets in a linear extension of inclusion. Distinct incomparable
components must also have different labels, even when their reachable sets have equal size. -/
theorem exists_sccOrder [Fintype V] (D : Digraph V) : ∃ b, IsSCCOrder D b := by
  classical
  let R (x : V) := Finset.univ.filter (Relation.ReflTransGen D.Adj x)
  have hmem (x y : V) : y ∈ R x ↔ Relation.ReflTransGen D.Adj x y := by simp [R]
  have sub {x y : V} (h : Relation.ReflTransGen D.Adj x y) : R y ⊆ R x :=
    fun z hz => (hmem x z).2 (h.trans ((hmem y z).1 hz))
  let : Fintype (LinearExtension (Finset V)) := inferInstanceAs (Fintype (Finset V))
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension (Finset V)) rfl).symm
  let b (x : V) : ℤ := (e (toLinearExtension (R x))).val
  refine ⟨b, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have he : e (toLinearExtension (R x)) = e (toLinearExtension (R y)) :=
        Fin.ext (Int.ofNat_inj.mp h)
      have hr : R x = R y := e.injective he
      exact ⟨(hmem x y).1 (hr ▸ (hmem y y).2 .refl),
        (hmem y x).1 (hr ▸ (hmem x x).2 .refl)⟩
    · rintro ⟨hxy, hyx⟩
      have hr := Finset.Subset.antisymm (sub hyx) (sub hxy)
      simp only [b, hr]
  · intro x y ha
    exact Int.ofNat_le.mpr (show (e (toLinearExtension (R y))).val ≤ _ from
      e.monotone (toLinearExtension.monotone (sub (.single ha))))

@[simp] theorem Linkage.card_starts [DecidableEq V] {D : Digraph V} {r} (U : Linkage D r) :
    U.starts.card = r := by
  have hinj : Function.Injective (fun i => (U.paths i).start) := by
    intro i j h
    by_contra hne
    apply U.disjoint hne (List.head_mem (U.paths i).nonempty)
    change (U.paths i).start ∈ (U.paths j).verts
    rw [show (U.paths i).start = (U.paths j).start from h]
    exact List.head_mem _
  simp [Linkage.starts, Finset.card_image_of_injective _ hinj]

@[simp] theorem Linkage.card_ends [DecidableEq V] {D : Digraph V} {r} (U : Linkage D r) :
    U.ends.card = r := by
  have hinj : Function.Injective (fun i => (U.paths i).finish) := by
    intro i j h
    by_contra hne
    apply U.disjoint hne (List.getLast_mem (U.paths i).nonempty)
    change (U.paths i).finish ∈ (U.paths j).verts
    rw [show (U.paths i).finish = (U.paths j).finish from h]
    exact List.getLast_mem _
  simp [Linkage.ends, Finset.card_image_of_injective _ hinj]

end GroupOptimization.DirectedPaths
