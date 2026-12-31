import GeneralDeltaIP.MarkedSegments.Family
import GeneralDeltaIP.Center.Results
import GeneralDeltaIP.RobustMarks.Remove

/-! # Charging a segment that leaves the center

Each such segment hits a deleted site or a mark missing from the
center. Otherwise both endpoints survive and the whole interval is
forced into the center. Disjoint segments charge distinct sites.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {A R X : Finset V} {T : Finset (State V)}
    {M : List (State V)} {n b d t : ℕ} {L : Fin t → List (State V)}

private theorem survives (C : Center f (R \ X) T) (block : Block A n M)
    (walk : Trail f R M) (avoid : Disjoint (used M) (X ∪ (A \ sites T))) :
    ∀ x ∈ M, x ∈ T := by
  have clean (x) (hx : x ∈ M) : x.1 ∉ X ∪ (A \ sites T) :=
    disjoint_left.mp avoid (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have onMark (x) (hx : x ∈ M) (hm : x.1 ∈ A) : x ∈ T := by
    apply stable_full C.stable
    by_contra miss
    exact clean x hx (mem_union_right _ (mem_sdiff.mpr ⟨hm, miss⟩))
  exact C.between M walk.1 block.ne
    (fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, fun hit ↦ clean x hx (mem_union_left _ hit)⟩)
    (onMark _ (List.head_mem _) block.start) (onMark _ (List.getLast_mem _) block.stop)

theorem safe (robust : Robust f R A d) (small : b < d)
    (ok : ∀ i, Block A n (L i) ∧ Trail f R (L i))
    (dis : Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))) :
    SafePaths f R b 3 L := by
  intro X size T C
  let bad := X ∪ (A \ sites T)
  let lost := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have hit (i : lost) : ∃ v : bad, v.val ∈ used (L i) := by
    obtain ⟨_, x, hx, miss⟩ := mem_filter.mp i.property
    have meet : ¬ Disjoint (used (L i)) bad :=
      fun avoid ↦ miss (survives C (ok i).1 (ok i).2 avoid x hx)
    obtain ⟨v, hv, hb⟩ := not_disjoint_iff.mp meet
    exact ⟨⟨v, hb⟩, hv⟩
  choose site mem using hit
  have inj : Function.Injective site := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis (fun h ↦ ne (Subtype.ext h))) (mem i) (eq.symm ▸ mem j)
  have le : lost.card ≤ bad.card := by simpa using Fintype.card_le_of_injective site inj
  have bound := robust.2 X (size.trans_lt small) T C
  exact le.trans ((card_union_le ..).trans (by omega))

end GroupOptimization.GeneralDeltaIP.Flow.MarkedSegments
