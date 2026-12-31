import GeneralDeltaChallenges.CriticalLift
import GeneralDeltaIP.Mirror.Basic
import GeneralDeltaIP.LiveCore.Results

/-! # Projection of literal walks to physical sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

@[simp] theorem in_both : x ∈ both R ↔ x.1 ∈ R := by simp [both]

theorem sites_sub : sites S ⊆ R ↔ S ⊆ both R := by
  rw [sites,image_subset_iff]
  exact ⟨fun h _ m ↦ in_both.mpr (h _ m),fun h _ m ↦ in_both.mp (h m)⟩

theorem both_sites (S : Finset (State V)) : S ⊆ both (sites S) :=
  sites_sub.mp le_rfl

theorem sites_mono (h : S ⊆ T) : sites S ⊆ sites T :=
  Finset.image_mono _ h

theorem mate_twice (x : State V) : mate (mate x) = x := by simp [mate]

theorem mate_distinct (x : State V) : mate x ≠ x := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [mate]

theorem both_stable (f : I → Dart V) (R : Finset V) :
    (lift (Set.range f)).Stable (both R) :=
  fun x h ↦ in_both.mpr ((in_both (x := x)).mp h)

theorem lift_edge (e : (directed f).Adj x y) : (lift (Set.range f)).adj x y := by
  obtain ⟨i,e⟩ := e
  exact ⟨_,⟨i,rfl⟩,Or.inl e⟩

private theorem list_walk (L : List (State V)) (ne : L ≠ [])
    (chain : L.IsChain (directed f).Adj) (inside : ∀ w ∈ L, w ∈ S) :
    ∃ k, (lift (Set.range f)).Walk S k (L.head ne) (L.getLast ne) := by
  induction L with
  | nil => simp at ne
  | cons a L ih =>
    cases L with
    | nil => exact ⟨0,.here (inside _ (by simp))⟩
    | cons b L =>
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨k,h⟩ := ih (by simp) tail (fun w hw ↦ inside w (List.mem_cons_of_mem _ hw))
      exact ⟨k+1,.step (inside a (by simp)) (lift_edge edge) h⟩

theorem negative_of_conflict (strong : SimpleIsStronglyConnectedSet (directed f) S)
    (supp : sites S ⊆ R) (not_sheet : ¬ Sheet S) : Negative f R := by
  unfold Sheet at not_sheet
  push Not at not_sheet
  obtain ⟨x,hx,hm⟩ := not_sheet
  obtain ⟨p,rfl,hp,inside⟩ := strong.2 x hx (mate x) hm
  obtain ⟨k,path⟩ := list_walk p.verts p.nonempty p.chain inside
  exact ⟨k,p.start,mate_distinct _,k,le_rfl,by
    change (lift (Set.range f)).Walk (both R) k p.start (mate p.start)
    rw [← hp]
    exact path.mono (sites_sub.mp supp)⟩

end GroupOptimization.GeneralDeltaIP.Flow
