import GeneralDeltaIP.FlowEquality.Select

/-! # Anchored fence in the presence of paired components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

namespace MarkedSegments
variable {M : List (State V)} {L : Fin t → List (State V)}

private theorem survivesHub (C : Equality.Hub f (R \ X) T) (block : Block A n M)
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

theorem safeHub (robust : HubRobust f R A d) (small : b < d)
    (ok : ∀ i, Block A n (L i) ∧ Trail f R (L i))
    (dis : Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))) :
    HubSafePaths f R b 3 L := by
  intro X size T C
  let bad := X ∪ (A \ sites T)
  let lost := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have hit (i : lost) : ∃ v : bad, v.val ∈ used (L i) := by
    obtain ⟨_, x, hx, miss⟩ := mem_filter.mp i.property
    have meet : ¬ Disjoint (used (L i)) bad :=
      fun avoid ↦ miss (survivesHub C (ok i).1 (ok i).2 avoid x hx)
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

end MarkedSegments

open MarkedSegments

theorem markedHubSegments : HubMarkedSegments := by
  intro I V f R A b n d t pos small size robust M walk sub
  obtain ⟨L, ok, dis⟩ := intervals t pos walk
    (size.trans (robust.1.symm.trans_le (length_marks sub)))
  have insideM (x) (hx : x ∈ forward L) : x ∈ M := by
    obtain ⟨i, _, mem⟩ := mem_biUnion.mp hx
    exact (ok i).2.2 x (List.mem_toFinset.mp mem)
  let S (i) := (marks A (L i)).toFinset
  refine ⟨L, S, ⟨⟨?_, dis⟩, safeHub robust small (fun i ↦ ⟨(ok i).1, (ok i).2.1⟩) dis,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨block, trail, _⟩ := ok i
    exact ⟨block.ne, trail.1.imp_of_mem_imp fun x y hx hy edge ↦
      ⟨trail.2.2 x hx, trail.2.2 y hy, edge⟩, trail.2.1⟩
  · intro x hx hm
    exact mate_distinct x (List.inj_on_of_nodup_map walk.2.1 (insideM _ hm) (insideM _ hx) rfl)
  · exact fun _ _ hx ↦ List.mem_toFinset.mpr (mem_marks.mp (List.mem_toFinset.mp hx)).1
  · intro i v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_marks.mp (List.mem_toFinset.mp hx)).2
  intro i
  have nd : (L i).Nodup := List.Nodup.of_map _ (ok i).2.1.2.1
  have simple : (marks A (L i)).Nodup := nd.filter _
  exact (ok i).1.many.trans_eq (List.toFinset_card_of_nodup simple).symm

theorem markedHubAnchors (robust : HubRobust f R A d) (small : b < d)
    (marks : sites S ⊆ A) {P : Linkage (inside f R) n}
    (left : P.starts ⊆ S) (right : P.ends ⊆ S.image mate) :
    HubAnchored f R b 4 P := by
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

namespace Homes
open Tracks
variable {J : Fin t → List (State V)} {F : Fin t → Finset (State V)}

theorem rerouteHub (light : HubPhysicalLight f R b 3 z B)
    (parts : HubSegments f R A b n J F) (linked : Linked f R A) (i : Fin t) :
    ∃ P : Linkage (inside f R) n, P.starts ⊆ F i ∧ P.ends ⊆ (F i).image mate ∧
      (crowded P J z).card ≤ B n := by
  have sh := parts.sheet.shrink ((parts.onPath i).trans (on_segment J i))
  have size : n ≤ ((F i).image mate).card := by
    rw [← sh.opposite.card_sites,same_sites,sh.card_sites]
    exact parts.size i
  have req := linked _ _ sh sh.opposite (parts.marks i)
    (by rw [same_sites]; exact parts.marks i) n (parts.size i) size
  exact light _ le_rfl (inside_display _ _) J parts.paths parts.safe _ _ sh req

theorem selectedHub (parts : HubSegments f R A b n J F)
    (robust : HubRobust f R A d) (small : b < d)
    (e : Fin r ↪ Fin t) (i : Fin r) (size : k + r*z ≤ n)
    (P : Linkage (inside f R) n) (hs : P.starts ⊆ F (e i)) (ht : P.ends ⊆ (F (e i)).image mate)
    (few : ∀ j, i ≠ j → e j ∉ crowded P J z) :
    ∃ T ⊆ (J (e i)).toFinset, HubEntry f R b 8 T ∧
        Joins (exterior (inside f R) (forward (J ∘ e))) T (T.image mate) k := by
  have light (j) (ne : i ≠ j) : j ∉ crowded P (J ∘ e) z := fun h ↦
    few j ne (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  obtain ⟨g,avoid⟩ := spare P (J ∘ e) i light size
  have home := parts.onPath (e i)
  have anc := markedHubAnchors robust small (parts.marks (e i)) hs ht
  obtain ⟨l,r'⟩ := pick_ends P g
  apply trimHubRequest f R b k _ _ (parts.sheet.shrink (forward_select _ e))
    (on_segment (J ∘ e) i) (pick P g) (l.trans (hs.trans home))
    (r'.trans (ht.trans (image_mono _ home))) (anc.pick g)
  · exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl
  exact fun a _ hx ↦ home_only (fun j ne ↦ avoid j ne a) hx rfl

end Homes

theorem forcedHubBoard : HubForcedBoard := by
  intro p b s hs
  obtain ⟨z,K,hz,light⟩ := hubLight s hs
  let r := p+1
  obtain ⟨k,hk,offers⟩ := simultaneousHub p (2*z) K r
  let n := k + r*(2*z)
  obtain ⟨t,_,select⟩ := independentSet r (K n)
  let d := b+1+t*n
  have small : b < d := by dsimp [d]; omega
  refine ⟨d,small,?_⟩
  intro V I inst f R pack M A trail sub linked robust
  by_contra missing
  have first := hubReadings f R b 3 _ _ (light f R b 6
    (fun h ↦ missing (by
      obtain ⟨D,reg,sh,F,anc⟩ := h
      exact ⟨D,reg,sh,F,fun X sz T C ↦ (anc X sz T C).trans
        (Nat.mul_le_mul_right _ (by decide))⟩)))
  have second := hubReadings f R b 17 _ _ (light f R b 34 missing)
  obtain ⟨L,S,parts⟩ := markedHubSegments f R A b n d t (by dsimp [n]; omega)
    small (by dsimp [d]; omega) robust M trail sub
  choose P l h cost using Homes.rerouteHub first parts linked
  obtain ⟨e,avoid⟩ := select (fun i ↦ crowded (P i) L (2*z)) cost
  choose T inHome entry req using fun i ↦ Homes.selectedHub parts robust small e i
    (k := k) (z := 2*z) le_rfl (P (e i)) (l _) (h _) (avoid i)
  have paths : PhysicalPaths (inside f R) (L ∘ e) :=
    ⟨fun i ↦ parts.paths.1 (e i),fun _ _ ne ↦ parts.paths.2 (e.injective.ne ne)⟩
  have sh := parts.sheet.shrink (forward_select L e)
  have samples := offers f R b 8 pack second (exterior (inside f R) (forward (L ∘ e)))
    (fun _ _ a ↦ a.1) (exterior_display (inside_display _ _) _) T
    (fun i ↦ ⟨sh.shrink ((inHome i).trans (on_segment (L ∘ e) i)),entry i,req i⟩)
  exact (Nat.not_succ_le_self p) (plainReturn f R p r _ paths pack T inHome samples)

theorem hubFence : HubFence := by
  intro p b s hs
  obtain ⟨d,large,get⟩ := forcedHubBoard p b s hs
  refine ⟨(p+1)*(2*d*(d+1)),?_⟩
  intro V I _ f R pack keep
  have size : d ≤ (p+1)*(2*d*(d+1)) := by
    exact (show d ≤ 2*d by omega).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨L,A,trail,sub,robust⟩ := hubMarks f R p d (by omega) pack keep
  have stable : HubPersistent f R d := fun X sz ↦ keep X (sz.trans size)
  exact get f R pack L A trail sub (hubLinks _ _ _ _ stable robust) robust

end GroupOptimization.GeneralDeltaIP.Flow
