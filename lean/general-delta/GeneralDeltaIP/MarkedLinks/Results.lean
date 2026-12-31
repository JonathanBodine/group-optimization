import GeneralDeltaChallenges.MarkedLinks
import GeneralDeltaIP.RobustMarks.Remove
import GroupOptimization.Digraph.Menger

/-! # State-disjoint links between robust marks

A sheet uses distinct physical sites. Deleting fewer states than
the size of either sheet therefore leaves an endpoint from each in
the surviving center. Its paths avoid every deleted state, giving
the separator condition for the directed set version of Menger.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

private theorem joins_of_avoiding {V : Type} [Fintype V] {D : Digraph V}
    {S T : Finset V} {n : ℕ}
    (paths : ∀ X : Finset V, X.card < n → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding D s t X) :
    Joins D S T n := (setMenger D S T n).mpr paths

variable {V I : Type} {f : I → Dart V} {R A : Finset V} {S U X : Finset (State V)}

theorem Sheet.card_sites (sheet : Sheet S) : (sites S).card = S.card := by
  apply card_image_iff.mpr
  intro x hx y hy eq
  exact (mate_cases eq).resolve_right fun same ↦ sheet y hy (same ▸ hx)

private theorem endpoint (sheet : Sheet S) (sub : sites S ⊆ A) (C : Center f R U)
    (small : (A \ sites U).card < S.card) : ∃ x ∈ S, x ∈ U := by
  by_contra! miss
  have incl : sites S ⊆ A \ sites U := by
    intro v hv
    refine mem_sdiff.mpr ⟨sub hv, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact fun mem ↦ miss x hx (stable_full C.stable mem)
  exact small.not_ge (sheet.card_sites.symm.trans_le (card_le_card incl))

private theorem center_path (C : Center f (R \ sites X) U)
    {s t} (hs : s ∈ U) (ht : t ∈ U) : WalkAvoiding (inside f R) s t X := by
  obtain ⟨p, start, stop, mem⟩ := C.strong.2 s hs t ht
  have safe (x) (hx : x ∈ p.verts) : x.1 ∈ R ∧ x.1 ∉ sites X :=
    mem_sdiff.mp (C.sub (mem_image_of_mem _ (mem x hx)))
  have chain : p.verts.IsChain (inside f R).Adj :=
    p.chain.imp_of_mem_imp fun a b ha hb edge ↦ ⟨(safe a ha).1, (safe b hb).1, edge⟩
  refine ⟨⟨p.verts, p.nonempty, chain⟩, start, stop, ?_⟩
  exact fun x hx hit ↦ (safe x hx).2 (mem_image_of_mem _ hit)

theorem markedLinks : MarkedLinks := by
  intro V I _ f R A d persist robust S T hs ht sa ta n ns nt
  apply joins_of_avoiding
  intro X small
  have size : (sites X).card < n := card_image_le.trans_lt small
  have lt : (sites X).card < d :=
    size.trans_le (ns.trans (hs.card_sites.symm.trans_le ((card_le_card sa).trans_eq robust.1)))
  obtain ⟨U, C⟩ := persist (sites X) lt.le
  have bound := (robust.2 (sites X) lt U C).trans_lt size
  obtain ⟨s, sm, su⟩ := endpoint hs sa C (bound.trans_le ns)
  obtain ⟨t, tm, tu⟩ := endpoint ht ta C (bound.trans_le nt)
  exact ⟨s, sm, t, tm, center_path C su tu⟩

end GroupOptimization.GeneralDeltaIP.Flow
