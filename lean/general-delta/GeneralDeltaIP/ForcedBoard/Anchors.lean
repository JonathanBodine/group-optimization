import GeneralDeltaChallenges.Segments
import GeneralDeltaIP.TransferCenter.Results
import GeneralDeltaIP.MarkedLinks.Results
import GeneralDeltaIP.Tracks.Anchor

/-! # A surviving path between marks belongs to the center

Charge every failure to a visit to a deleted site or to a mark
outside the center. Each site costs at most two linkage paths.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem marked_anchors (robust : Robust f R A d) (small : b < d)
    (marks : sites S ⊆ A) {P : Linkage (inside f R) n}
    (left : P.starts ⊆ S) (right : P.ends ⊆ S.image mate) :
    Anchored f R b 4 P := by
  intro X hx T center
  let Y := both (X ∪ (A \ sites T))
  have loss := robust.2 X (hx.trans_lt small) T center
  have size : Y.card ≤ 4 * X.card := by
    have := card_union_le X (A \ sites T)
    simp only [Y,both,card_product,card_univ,Fintype.card_bool]
    omega
  have on {x : State V} (hm : x.1 ∈ A) (out : x ∉ Y) : x ∈ T := by
    apply stable_full center.stable
    exact by_contra fun miss ↦ out (in_both.mpr (mem_union_right _ (mem_sdiff.mpr ⟨hm,miss⟩)))
  refine le_trans (card_le_card ?_) ((Access.hits P Y).trans size)
  intro i hi
  obtain ⟨v,mv,lost⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,fun ok ↦ lost ?_⟩
  have start : (P.paths i).start ∈ S := left (mem_image_of_mem _ (mem_univ i))
  have stop : (P.paths i).finish ∈ S.image mate := right (mem_image_of_mem _ (mem_univ i))
  obtain ⟨w,hw,eq⟩ := mem_image.mp stop
  have initial := on (marks (mem_image_of_mem Prod.fst start)) (ok _ (List.head_mem _))
  have last : (P.paths i).finish ∈ T :=
    on (marks (mem_image.mpr ⟨w,hw,show (mate w).1 = _ from congrArg Prod.fst eq⟩)) (ok _ (List.getLast_mem _))
  have insideR : ∀ x ∈ (P.paths i).verts, x.1 ∈ R := by
    apply (P.paths i).chain.induction (fun x ↦ x.1 ∈ R) _ (fun _ _ e _ ↦ e.2.1)
    exact fun _ ↦ (mem_sdiff.mp (center.sub (mem_image_of_mem _ initial))).1
  apply center.between _ ((P.paths i).chain.imp (fun _ _ a ↦ a.2.2)) (P.paths i).nonempty
    _ initial last v mv
  intro x mx
  exact mem_sdiff.mpr ⟨insideR x mx, fun bad ↦ ok x mx (in_both.mpr (mem_union_left _ bad))⟩

end GroupOptimization.GeneralDeltaIP.Flow
