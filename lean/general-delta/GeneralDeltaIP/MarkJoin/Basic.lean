import GeneralDeltaChallenges.MarkFan
import GeneralDeltaIP.MarkInside.Basic

/-! # Connected sets over a restricted edge set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E F : Set ι} {x y : V} {A B : Set V}

theorem Near.mono (edge : Near G E x y) (sub : E ⊆ F) : Near G F x y := by
  obtain ⟨i,h,m⟩ := edge
  exact ⟨i,sub h,m⟩

theorem Near.symm (edge : Near G E x y) : Near G E y x := by
  obtain ⟨i,h,m⟩ := edge
  exact ⟨i,h,m.symm⟩

theorem Joined.mono (h : Joined G E A) (sub : E ⊆ F) : Joined G F A := by
  intro P step
  exact h P fun u hu v hv uv ↦ step u hu v hv (uv.mono sub)

theorem Joined.empty (G : Ends ι V) (E : Set ι) : Joined G E ∅ := by
  rintro _ _ _ ⟨⟩

theorem Joined.bridge (ha : Joined G E A) (hb : Joined G E B)
    (ax : x ∈ A) (by' : y ∈ B) (xy : x = y ∨ Near G E x y) : Joined G E (A ∪ B) := by
  intro P step
  have spread {T : Set V} (ht : Joined G E T) (sub : T ⊆ A ∪ B) :=
    ht P fun u hu v hv ↦ step u (sub hu) v (sub hv)
  have ab : P x ↔ P y := by
    rcases xy with rfl|h
    · exact Iff.rfl
    exact ⟨step _ (.inl ax) _ (.inr by') h,step _ (.inr by') _ (.inl ax) h.symm⟩
  have left := spread ha Set.subset_union_left
  have right := spread hb Set.subset_union_right
  intro u hu pu v hv
  have base : P x := hu.elim (fun h ↦ left _ h pu _ ax)
    fun h ↦ ab.mpr (right _ h pu _ by')
  exact hv.elim (left _ ax base v) (right _ by' (ab.mp base) v)

theorem Joined.union (ha : Joined G E A) (hb : Joined G E B) (meet : (A ∩ B).Nonempty) :
    Joined G E (A ∪ B) := by
  obtain ⟨_,a,b⟩ := meet
  exact ha.bridge hb a b (.inl rfl)

theorem Line.mono {m : ℕ} {l : Fin m → V} (h : Line G E l) (sub : E ⊆ F) : Line G F l :=
  ⟨h.1,fun i j eq ↦ (h.2 i j eq).mono sub⟩

end GroupOptimization.GeneralDeltaIP.Mark
