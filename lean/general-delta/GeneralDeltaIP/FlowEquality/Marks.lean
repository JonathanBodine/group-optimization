import GeneralDeltaIP.FlowEquality.Anchor

/-! # Robust marks and links using only self-mate sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R X A : Finset V}
  {B : Finset (Finset (State V))} {S U' : Finset (State V)} {d : ℕ}
  {L U W : List (State V)}

namespace MarkIntervals

open private divide charge from GeneralDeltaIP.MarkIntervals.Results

private theorem throughHub {m : State V} (C : Equality.Hub f R S)
    (walk : Trail f R (U ++ m :: W)) (left : Meets U S) (right : Meets (m :: W) S) :
    m ∈ S := by
  obtain ⟨u, hu, start⟩ := left
  obtain ⟨w, hw, stop⟩ := right
  rcases List.mem_cons.mp hw with rfl | hw
  · exact stop
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨c, e, rfl⟩ := List.append_of_mem hw
  let K := (u :: b ++ m :: c) ++ [w]
  have sub : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
    ⟨a, e, by simp [K]⟩
  exact C.between K (walk.1.infix sub) (by simp [K])
    (fun x hx ↦ walk.2.2 x (sub.subset hx)) (by simpa [K] using start)
    (by simpa [K] using stop) m (by simp [K])

private theorem meetingHub (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (rich : Eludes (touched B L) d) (size : X.card ≤ d) (C : Equality.Hub f (R \ X) S) :
    Meets L S := by
  obtain ⟨T, mem, avoid⟩ := rich X size
  obtain ⟨ht, x, hx, xt⟩ := mem_filter.mp mem
  obtain ⟨H, sub, center⟩ := family T ht
  have inside := subset_sdiff.mpr ⟨center.sub.trans sub, avoid⟩
  exact ⟨x, hx, C.contains center inside xt⟩

theorem chooseHubMark (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (walk : Trail f R (U ++ W)) (left : Eludes (touched B U) d)
    (right : Eludes (touched B W) d) :
    ∃ m ∈ used (U ++ W), ∀ X : Finset V, X.card ≤ d → ∀ S, Equality.Hub f (R \ X) S →
      Disjoint (used (U ++ W)) X → m ∈ sites S := by
  cases W with
  | nil =>
    obtain ⟨T, mem, _⟩ := right ∅ (by simp)
    obtain ⟨x, hx, _⟩ := (mem_filter.mp mem).2
    simp at hx
  | cons m W =>
    refine ⟨m.1, used_mem (by simp), ?_⟩
    intro X size S C avoid
    have clean : Trail f (R \ X) (U ++ m :: W) := by
      refine ⟨walk.1, walk.2.1, fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, ?_⟩⟩
      exact disjoint_left.mp avoid (used_mem hx)
    have inside := throughHub C clean (meetingHub family left size C) (meetingHub family right size C)
    exact mem_image_of_mem _ inside

theorem selectHubMarks (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (n : ℕ) (walk : Trail f R L) (rich : Eludes (touched B L) (2*n*(d+1))) :
    ∃ A ⊆ used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d → ∀ S, Equality.Hub f (R \ X) S →
      (A \ sites S).card ≤ (used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U, Z, rfl, left, rest⟩ := cut_eludes rich
    obtain ⟨V', W, rfl, right, tail⟩ := cut_eludes rest
    rw [← List.append_assoc] at walk ⊢
    obtain ⟨pair, suffix, dis⟩ := divide walk
    obtain ⟨m, mem, keep⟩ := chooseHubMark family pair left right
    obtain ⟨A, sub, card, bound⟩ := ih suffix tail
    have fresh : m ∉ A := fun hm ↦ disjoint_left.mp dis mem (sub hm)
    have union : used ((U ++ V') ++ W) = used (U ++ V') ∪ used W := by simp [used]
    rw [union]
    refine ⟨insert m A, insert_subset (mem_union_left _ mem) (sub.trans subset_union_right),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro X size S C
    exact charge dis (bound X size S C) (keep X size S C)

end MarkIntervals

theorem hubIntervals : HubMarkIntervals := by
  intro V I _ f R B L d family walk rich
  obtain ⟨A, sub, card, bound⟩ := MarkIntervals.selectHubMarks family d walk rich
  exact ⟨L, A, walk, sub, card, fun X size S C ↦
    (bound X size.le S C).trans (card_le_card inter_subset_right)⟩

theorem hubMarks : HubRobustMarks := by
  intro V I _ f R p d _ pack family
  let B := univ.filter fun S ↦ ∃ H ⊆ R, Equality.Hub f H S
  have centers (S) : S ∈ B ↔ ∃ H ⊆ R, Equality.Hub f H S := by simp [B]
  have cluster : Cluster f R B := by
    constructor
    · intro S mem
      obtain ⟨_,_,c⟩ := (centers S).mp mem
      exact c.strong
    · intro S mem
      obtain ⟨_,le,c⟩ := (centers S).mp mem
      exact c.sub.trans le
    intro S mem
    obtain ⟨_,_,c⟩ := (centers S).mp mem
    exact c.stable
  have eludes : Eludes B ((p+1)*(2*d*(d+1))) := by
    intro X small
    obtain ⟨S,c⟩ := family X small
    exact ⟨S,(centers S).mpr ⟨_,sdiff_subset,c⟩,disjoint_left.mpr fun _ h ↦
      (mem_sdiff.mp (c.sub h)).2⟩
  obtain ⟨L,trail,rich⟩ := denseTrail f R B p _ cluster (pack.mono (subset_univ _)) eludes
  exact hubIntervals f R B L d (fun S ↦ (centers S).mp) trail rich

section

open private joins_of_avoiding from GeneralDeltaIP.MarkedLinks.Results
variable {U X : Finset (State V)}

private theorem hubEndpoint (sheet : Sheet S) (sub : sites S ⊆ A) (C : Equality.Hub f R U)
    (small : (A \ sites U).card < S.card) : ∃ x ∈ S, x ∈ U := by
  by_contra! miss
  have incl : sites S ⊆ A \ sites U := by
    intro v hv
    refine mem_sdiff.mpr ⟨sub hv, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact fun mem ↦ miss x hx (stable_full C.stable mem)
  exact small.not_ge (sheet.card_sites.symm.trans_le (card_le_card incl))

private theorem hubPath (C : Equality.Hub f (R \ sites X) U)
    {s t} (hs : s ∈ U) (ht : t ∈ U) : WalkAvoiding (inside f R) s t X := by
  obtain ⟨p, start, stop, mem⟩ := C.strong.2 s hs t ht
  have safe (x) (hx : x ∈ p.verts) : x.1 ∈ R ∧ x.1 ∉ sites X :=
    mem_sdiff.mp (C.sub (mem_image_of_mem _ (mem x hx)))
  have chain : p.verts.IsChain (inside f R).Adj :=
    p.chain.imp_of_mem_imp fun a b ha hb edge ↦ ⟨(safe a ha).1, (safe b hb).1, edge⟩
  refine ⟨⟨p.verts, p.nonempty, chain⟩, start, stop, ?_⟩
  exact fun x hx hit ↦ (safe x hx).2 (mem_image_of_mem _ hit)

theorem hubLinks : HubMarkedLinks := by
  intro V I _ f R A d persist robust S T hs ht sa ta n ns nt
  apply joins_of_avoiding
  intro X small
  have size : (sites X).card < n := card_image_le.trans_lt small
  have lt : (sites X).card < d :=
    size.trans_le (ns.trans (hs.card_sites.symm.trans_le ((card_le_card sa).trans_eq robust.1)))
  obtain ⟨U, C⟩ := persist (sites X) lt.le
  have bound := (robust.2 (sites X) lt U C).trans_lt size
  obtain ⟨s, sm, su⟩ := hubEndpoint hs sa C (bound.trans_le ns)
  obtain ⟨t, tm, tu⟩ := hubEndpoint ht ta C (bound.trans_le nt)
  exact ⟨s, sm, t, tm, hubPath C su tu⟩

end

end GroupOptimization.GeneralDeltaIP.Flow
