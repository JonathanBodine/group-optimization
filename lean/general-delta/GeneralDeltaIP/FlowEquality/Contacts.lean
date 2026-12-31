import GeneralDeltaIP.FlowEquality.Marks

/-! # Transferring hub access through sparse contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

namespace Access
open private join from GeneralDeltaIP.TransferCenter.Paths

theorem throughHub (sub : G ≤ inside f R) (center : Equality.Hub f (R \ X) T)
    (p : DirPath G) (inward : ∃ x ∈ T, WalkAvoiding G x p.start (both X))
    (outward : ∃ y ∈ T, WalkAvoiding G p.finish y (both X))
    (safe : p.toDirWalk.Avoids (both X)) : ∀ v ∈ p.verts, v ∈ T := by
  obtain ⟨x, hx, a, first, ha, avoidA⟩ := inward
  obtain ⟨y, hy, b, hb, last, avoidB⟩ := outward
  obtain ⟨w, left, right, mem⟩ := join a p.toDirWalk ha
  obtain ⟨L, source, sink, vertices⟩ := join w b (right.trans hb.symm)
  have initial : L.start ∈ T := by rwa [source, left, first]
  have final : L.finish ∈ T := by rwa [sink, last]
  have insideR : ∀ v ∈ L.verts, v.1 ∈ R := by
    apply L.chain.induction (fun v ↦ v.1 ∈ R) L.verts (fun _ _ e _ ↦ (sub e).2.1)
    exact fun _ ↦ (mem_sdiff.mp (sites_sub.mp center.sub initial |> in_both.mp)).1
  have live (v) (hv : v ∈ L.verts) : v.1 ∈ R \ X := by
    refine mem_sdiff.mpr ⟨insideR _ hv, fun hit ↦ ?_⟩
    have lost : v ∈ both X := in_both.mpr hit
    rw [vertices, mem] at hv
    exact hv.elim (fun h ↦ h.elim (fun h ↦ avoidA v h lost) (fun h ↦ safe v h lost))
      (fun h ↦ avoidB v h lost)
  intro v hv
  exact center.between L.verts (L.chain.imp fun _ _ h ↦ (sub h).2.2)
    L.nonempty live initial final _ ((vertices v).mpr (Or.inl ((mem v).mpr (Or.inr hv))))

end Access

open private start_inj endpoint_bound from GeneralDeltaIP.TransferCenter.Results

theorem transferHub {I V : Type} [Fintype V] {f : I → Dart V} {R : Finset V}
    {D : Digraph (State V)} {s r b c : ℕ} (sub : D ≤ inside f R)
    (P : Linkage D s) (Q : Linkage D r) (anchor : HubAnchored f R b c Q)
    (e d : Fin s ↪ Fin r)
    (top : TransferTwo D (univ.image (fun i ↦ (Q.paths (d i)).start)) P.starts)
    (bot : TransferTwo D P.ends (univ.image (fun i ↦ (Q.paths (e i)).finish))) :
    HubAnchored f R b (2*c+10) P := by
  intro X small T center
  have budget := anchor X small T center
  let F := univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (P.paths i).start (both X)
  let B := univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (P.paths i).finish y (both X)
  let H := univ.filter fun i ↦ ¬ (P.paths i).toDirWalk.Avoids (both X)
  have front : F.card ≤ c*X.card + 2*(both X).card := by
    refine (Access.forward (D := D) (both X) T
      (a := fun i ↦ (Q.paths (d i)).start) (b := fun i ↦ (P.paths i).start)
      ((start_inj Q).comp d.injective) (top _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T d _ (fun i ↦
      List.head_mem (Q.paths (d i)).nonempty)).trans budget) _
  have back : B.card ≤ c*X.card + 2*(both X).card := by
    have inj : Function.Injective (fun i ↦ (P.paths i).finish) := by
      intro i j eq
      by_contra ne
      have mem : (P.paths i).finish ∈ (P.paths j).verts := by
        rw [show (P.paths i).finish = (P.paths j).finish from eq]
        exact List.getLast_mem _
      exact P.disjoint ne (List.getLast_mem _) mem
    refine (Access.backward (D := D) (both X) T (b := fun i ↦ (Q.paths (e i)).finish)
      inj (bot _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T e _ (fun i ↦
      List.getLast_mem (Q.paths (e i)).nonempty)).trans budget) _
  have hit : H.card ≤ (both X).card := Access.hits P _
  have cover : (univ.filter (fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T)) ⊆ F ∪ B ∪ H := by
    intro i hi
    obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
    by_contra missing
    simp only [F, B, H, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at missing
    exact out (Access.throughHub sub center (P.paths i) missing.1.1 missing.1.2 missing.2 v hv)
  have size : (both X).card = X.card*2 := by simp [both]
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have := card_union_le F B
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

open Tracks

theorem HubAnchored.shrink (h : HubAnchored f R b c Q) (P : Linkage G m) (e : Fin m ↪ Fin r)
    (sub : ∀ i, (P.paths i).verts ⊆ (Q.paths (e i)).verts) : HubAnchored f R b c P := by
  intro X size T center
  refine le_trans ?_ (h X size T center)
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  obtain ⟨x,mx,bad⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,sub i mx,bad⟩

theorem HubAnchored.pick (h : HubAnchored f R b c Q) (e : Fin m ↪ Fin r) :
    HubAnchored f R b c (Tracks.pick Q e) := h.shrink _ e (fun _ _ hx ↦ hx)

theorem HubAnchored.cut {A : Set (State V)} (h : HubAnchored f R b c Q)
    (cut : OnSide Q A P) : HubAnchored f R b c P := by
  obtain ⟨e,mem,_⟩ := cut
  exact h.shrink _ e fun i x hx ↦ ((mem i x).mp hx).1

theorem HubSparseSheet.inside_arms (h : HubSparseSheet f R b c z K) (region : D ≤ inside f R)
    {A : Set (State V)} (sheet : ∀ x ∈ A, mate x ∉ A) (hp : P.arcGraph ≤ spanIn D A)
    (hq : Q.arcGraph ≤ spanIn D A) (pos : 1 ≤ m) (anc : HubAnchored f R b c Q)
    (min : RelMinimal P Q.arcGraph) : ¬ CommonContacts P Q z (K*m) := by
  have sub : spanIn D A ≤ inside f R := fun _ _ h ↦ region h.1
  have one : OneSheet (spanIn D A) := ⟨A,sheet,fun _ _ e ↦ e.2⟩
  exact h _ sub one (regard P hp) (regard Q hq) pos anc min

theorem hubSideCount (sparse : HubSparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : HubAnchored f R b c Q) (sub : Q.arcGraph ≤ H)
    (clean : Tracks.Clean Q u) (timed : Timed H u P) (min : RelMinimal P Q.arcGraph) (d : Bool) :
    (sideHits P Q z (side u d)).card ≤ 2^m * (K*m) := by
  obtain ⟨sheet,k,C,_,cut,small⟩ := sideMinimal P timed min d
  obtain ⟨l,E,cut',same⟩ := Tracks.cut_clean clean timed sub d
  rw [← same] at small
  by_contra! large
  obtain ⟨pos,contacts⟩ := commonSide (K := K) cut cut' hz large
  exact sparse.inside_arms region sheet (Tracks.clipped cut) (Tracks.clipped cut') pos
    (anc.cut cut') small contacts

theorem countHubHeavy [Fintype V] (sparse : HubSparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : HubAnchored f R b c Q)
    (timed : Timed Q.arcGraph u P) (min : RelMinimal P (selectQuiet Q u).arcGraph) :
    (heavy P Q (2*z)).card ≤ allowance K m := by
  let E := (quiet Q u).orderEmbOfFin rfl
  let F := selectQuiet Q u
  let A (d) := sideHits P F z (side u d)
  have bound (d) : (A d).card ≤ 2^m * (K*m) :=
    hubSideCount sparse hz region (anc.pick E.toEmbedding) (pick_arcs Q _)
      (clean_quiet Q u) timed min d
  have sub : heavy P Q (2*z) ⊆ exceptional P Q u ∪ (A true ∪ A false).image E := by
    intro j hj
    by_cases bad : j ∈ exceptional P Q u
    · exact mem_union_left _ bad
    have good : j ∈ quiet Q u := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro yes
      obtain ⟨x,mx,lo,hi,lt⟩ := (mem_filter.mp yes).2
      exact bad (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,Or.inl lt⟩)
    obtain ⟨i,rfl⟩ : j ∈ Set.range E := by unfold E; rw [range_orderEmbOfFin]; exact good
    have hit : i ∈ heavy P F (2*z) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have clear : i ∉ exceptional P F u := fun h ↦ bad
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,either_side hit clear,rfl⟩)
  have cost : (exceptional P Q u).card ≤ 3*m := timeExceptions timed
  have both := (card_union_le _ _).trans (add_le_add (bound true) (bound false))
  rw [allowance,two_mul (2^m * (K*m))]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add cost (card_image_le.trans both)))

theorem hubContact : HubContactReduction := by
  intro z K hz
  refine ⟨fun n ↦ allowance K (2*n), ?_⟩
  intro V I inst f R b c sparse D region disp r Q mirror anc S n sheet req
  obtain ⟨T,sub,lo,hi,u,choose⟩ :=
    timeChoice f D Q.arcGraph disp mirror (underlying Q) S n sheet req
  obtain ⟨P,start,finish,timed,min⟩ :=
    choose (selectQuiet Q u).arcGraph (pick_arcs Q _)
  let e := Fin.castLEEmb lo
  have limit := (countHubHeavy sparse hz region anc timed min).trans (allowance_mono K hi)
  obtain ⟨hs,ht⟩ := pick_ends P e
  exact ⟨pick P e, hs.trans (start.subset.trans sub),
    ht.trans (finish.subset.trans (image_mono _ sub)),
    (card_le_card (pick_heavy P Q (2*z) e)).trans limit⟩

theorem hubSheet : HubSheetReduction := by
  intro s hs
  obtain ⟨z,K,hz,hK,make⟩ := fenceContacts s hs
  refine ⟨z,K,hz,hK,?_⟩
  intro V I inst f R b c missing D sub sheet m r P Q pos anc min contacts
  obtain ⟨F,e,d,top,bot⟩ := make P Q pos min contacts
  exact missing ⟨D,sub,sheet,F,transferHub sub F.cols Q anc e d top bot⟩

theorem hubLight : HubLightReduction := by
  intro s hs
  obtain ⟨z,K,hz,_,sheet⟩ := hubSheet s hs
  obtain ⟨B,light⟩ := hubContact z K hz
  exact ⟨2*z,B,by omega,fun f R b c bad ↦ light f R b c (sheet f R b c bad)⟩

namespace Readings
variable {Q : Linkage D m} {e : (Fin r × Bool) ≃ Fin m}

theorem hubAnchored (safe : HubSafePaths f R b c L)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    HubAnchored f R b (2*c) Q := by
  intro X small T center
  let bad := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have bound : bad.card ≤ c * X.card := safe X small T center
  have size : ((bad ×ˢ (univ : Finset Bool)).image e).card ≤ 2*c * X.card := by
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm bad.card, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound
  apply le_trans _ size
  apply card_le_card
  intro i hi
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  obtain ⟨_, x, hx, outside⟩ := mem_filter.mp hi
  rw [eq] at hx
  refine mem_image.mpr ⟨(j, d), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    mem_univ _⟩, rfl⟩
  cases d with
  | false => exact ⟨x, hx, outside⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, List.mem_reverse.mp hy, fun hit ↦ outside (center.stable y hit)⟩

end Readings

theorem hubReadings : HubBothReadings := by
  intro V I f R b c z B light D sub display r L paths safe S n sheet joins
  obtain ⟨m, Q, e, eq⟩ := Readings.linkage display paths
  obtain ⟨P, left, right, bound⟩ := light D sub display Q (Readings.symmetric display eq)
    (Readings.hubAnchored safe eq) S n sheet joins
  exact ⟨P, left, right, (Readings.count P z eq).trans bound⟩

end GroupOptimization.GeneralDeltaIP.Flow
