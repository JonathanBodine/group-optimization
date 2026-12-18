import GroupOptimization.Minimization.Vectors

/-!
# Deterministic choice among priced entries

Return the greatest index among the cheapest eligible rows.
The arithmetic program forms the eligible minimum predicate and
uses a bounded search for the greatest witness.
-/

namespace GroupOptimization.Graphic

open GroupSFM.Machine Finset

variable {r : ℕ}

/-- Eligibility plus minimum price among the eligible rows. -/
def Least (ok : Fin r → Prop) (price : Fin r → ℚ) (i : Fin r) :=
  ok i ∧ ∀ j, ok j → price i ≤ price j

theorem exists_least {ok : Fin r → Prop} (price : Fin r → ℚ) (h : ∃ i, ok i) :
    ∃ i, Least ok price i := by
  classical
  let S := univ.filter ok
  have hs : S.Nonempty := by simpa [S,Finset.Nonempty]
  obtain ⟨i,hi,he⟩ := exists_min_image S price hs
  exact ⟨i,(mem_filter.mp hi).2,fun j hj ↦ he _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

noncomputable def cheapest (ok : Fin r → Prop) [DecidablePred ok] (price : Fin r → ℚ) :
    Option (Fin r) :=
  if h : ∃ i, ok i then some (pick (exists_least price h)) else none

theorem cheapest_none {ok : Fin r → Prop} [DecidablePred ok] {price : Fin r → ℚ}
    (h : cheapest ok price = none) : ∀ i, ¬ ok i := by
  simpa [cheapest] using h

theorem cheapest_some {ok : Fin r → Prop} [DecidablePred ok] {price : Fin r → ℚ}
    {i : Fin r} (h : cheapest ok price = some i) : Least ok price i := by
  unfold cheapest at h
  split at h
  · rename_i hx
    rw [← Option.some.inj h]
    exact pick_spec (exists_least price hx)
  · contradiction

end GroupOptimization.Graphic

namespace GroupOptimization.GroupSFM.Machine

open Graphic

def Value.chosenIndex {r : ℕ} (i : Option (Fin r)) : Value :=
  .pair (.bit i.isSome) (.idx ((i.map Fin.val).getD 0))

namespace Run

variable {Ω : Type*} {E : Env Ω} {r : Ω → ℕ}
  {ok : ∀ u, Fin (r u) → Prop} [∀ u, DecidablePred (ok u)]
  {price : ∀ u, Fin (r u) → ℚ}

theorem cheapestIndex (ha : SP E (fun u ↦ .vec (r u) fun i ↦ .bit (decide (ok u i))))
    (hc : SP E (fun u ↦ .rats (price u))) :
    SP E (fun u ↦ .chosenIndex (Graphic.cheapest (ok u) (price u))) := by
  have ht := ha.len.any (R := ok) fun _ l hi ↦ (ha.pull l).get (i := fun i ↦ i.2) hi
  refine ht.branchOn ?_ ?_
  · intro D l
    have h (u : {u // ∃ i, ok u i}) := Graphic.exists_least (price u.1) u.2
    let : ∀ u : {u // ∃ i, ok u i}, DecidablePred (Graphic.Least (ok u.1) (price u.1)) :=
      fun _ _ ↦ by unfold Graphic.Least; infer_instance
    have hi := (ha.len.pull l).selectIndex h ?_
    · refine ((yes D).both hi).congr fun i ↦ ?_
      rw [Graphic.cheapest,dite_eq_left i.2]
      rfl
    · intro _ p hi
      have hm := ha.pull (p.trans l)
      have hp := hc.pull (p.trans l)
      refine (hm.get (i := fun i ↦ i.2) hi).conj (hm.len.all
        (R := fun i j ↦ ok i.1.1 j → price i.1.1 i.2 ≤ price i.1.1 j) ?_)
      intro _ q hj
      exact ((hm.pull q).get (i := fun j ↦ j.2) hj).imp
        (((hp.entry hi).pull q).leQ ((hp.pull q).entry hj))
  · intro D _
    refine ((no D).both (zero D)).congr fun i ↦ ?_
    rw [Graphic.cheapest,dite_eq_right i.2]
    rfl

end Run

end GroupOptimization.GroupSFM.Machine
