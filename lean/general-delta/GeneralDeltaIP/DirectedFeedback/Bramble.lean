import GeneralDeltaChallenges.Feedback
import GeneralDeltaIP.SetPacking.Results
import GeneralDeltaIP.Heavy.Family

/-! # Strong regions that need many vertices to clear

If two regions are disjoint and the first contains a live set, the
second has a smaller packing limit. Hence all strong regions requiring
more than the preceding clearing bound meet each other.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Feedback

open Finset Packing BrambleWall
open scoped Classical

variable {V : Type} {D : Digraph V} {R A : Finset V} {a b t : ℕ}

def Bound (D : Digraph V) (a b : ℕ) : Prop :=
  ∀ R : Finset V, Limit (fun S ↦ S ⊆ R ∧ Live D S) a → Clears D R b

theorem beside (prev : Bound D a b) (lim : Limit (fun S ↦ S ⊆ R ∧ Live D S) (a+1))
    (ha : A ⊆ R) (live : Live D A) (T : Finset V) (sub : T ⊆ R) (sep : Disjoint A T) :
    Clears D T b := by
  apply prev
  intro n f hf
  exact lim.beside ⟨ha, live⟩ n f fun i ↦
    ⟨⟨(hf i).1.trans sub, (hf i).2⟩, sep.mono_right (hf i).1⟩

variable [Fintype V] [DecidableEq V]

theorem deletion (prev : Bound D a b) (lim : Limit (fun S ↦ S ⊆ R ∧ Live D S) (a+1))
    (avoid : ∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) :
    ∃ X : Finset V, X.card ≤ t ∧ ∀ S ⊆ R \ X, SimpleIsStronglyConnectedSet D S → Clears D S b := by
  let B := univ.filter fun S : Finset V ↦
    S ⊆ R ∧ SimpleIsStronglyConnectedSet D S ∧ ¬ Clears D S b
  have bramble : SimpleIsIntersectingBramble D B := by
    refine ⟨fun S hs ↦ (mem_filter.mp hs).2.2.1, ?_⟩
    intro S hs T ht
    obtain ⟨subS, _, failS⟩ := (mem_filter.mp hs).2
    obtain ⟨subT, _, failT⟩ := (mem_filter.mp ht).2
    by_contra empty
    have sep : Disjoint S T := by
      exact disjoint_left.mpr fun x hx hy ↦ empty ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
    apply failS
    refine ⟨∅, by simp, fun A ha live _ ↦ ?_⟩
    exact failT (beside prev lim (ha.trans subS) live T subT (sep.mono_left ha))
  by_contra none
  apply avoid B bramble
  intro X hit
  by_contra! small
  apply none
  refine ⟨X, small.le, fun S hs strong ↦ ?_⟩
  obtain ⟨sub, free⟩ := subset_sdiff.mp hs
  by_contra fail
  have mem : S ∈ B := mem_filter.mpr ⟨mem_univ _, sub, strong, fail⟩
  exact (hit S mem).ne_empty (disjoint_iff_inter_eq_empty.mp free)

end GroupOptimization.GeneralDeltaIP.Flow.Feedback
