import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.BlockingSmallMinimalCuts
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CuttingDependentLinksHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DifferenceOfBoundedRankHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MengerInWalkDigraph
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RankFromDisjointPaths
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalks

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

open Finset
open Equality (Access Cuts Dom Essential topDom)
open private Equality.minimal from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometry

variable {U : Type} [Fintype U] [DecidableEq U] (D : Digraph U) (S T A : Finset U)

private abbrev cuttingDependentLinks_aux_arcs (D : Digraph U) (S : Finset U) :=
  U ⊕ (↥S ⊕ {e : U × U // D.Adj e.1 e.2})

private def cuttingDependentLinks_aux_net :
    Network (Option (U × Bool)) (cuttingDependentLinks_aux_arcs D S) where
  r := none
  tail
    | .inl x => some (x,false)
    | .inr (.inl _) => none
    | .inr (.inr e) => some (e.val.1,true)
  head
    | .inl x => some (x,true)
    | .inr (.inl s) => some (s.val,false)
    | .inr (.inr e) => some (e.val.2,false)
  capacity
    | .inl x => if x ∈ A then 1 else ⊤
    | .inr _ => ⊤
  allowed := by rintro (x|e) <;> simp; exact em _

private def cuttingDependentLinks_aux_units (X : Finset U) :
    Set (cuttingDependentLinks_aux_arcs D S) := Sum.inl '' (X : Set U)

omit [Fintype U] in
private theorem cuttingDependentLinks_aux_access (X : Finset U) (x : U) :
    (cuttingDependentLinks_aux_net D S A).Reaches (cuttingDependentLinks_aux_units D S X)
        (some (x,true)) ↔ Access D S X x := by
  let N := cuttingDependentLinks_aux_net D S A
  let C := cuttingDependentLinks_aux_units D S X
  let P : Option (U × Bool) → Prop
    | none => True
    | some (v,false) => v ∈ S ∨ ∃ y, Access D S X y ∧ D.Adj y v
    | some (v,true) => Access D S X v
  constructor
  · have inv (v) (h : N.Reaches C v) : P v := by
      induction h with
      | refl => trivial
      | tail _ e ih =>
        obtain ⟨a,ha,rfl,rfl⟩ := e
        rcases a with u|s|a
        · have n : u ∉ X := fun m ↦ ha ⟨u,m,rfl⟩
          change u ∈ S ∨ ∃ y, Access D S X y ∧ D.Adj y u at ih
          rcases ih with m|⟨y,h,d⟩
          · exact Access.start m n
          exact Access.step h d n
        · exact Or.inl s.property
        exact Or.inr ⟨_,ih,a.property⟩
    exact fun h ↦ inv _ h
  intro a
  have push (x : U) (h : N.Reaches C (some (x,false))) (out : x ∉ X) :
      N.Reaches C (some (x,true)) :=
    Relation.ReflTransGen.tail h ⟨.inl x,by simp [C,cuttingDependentLinks_aux_units,out],rfl,rfl⟩
  induction a with
  | @start v m n =>
    apply push v _ n
    exact Relation.ReflTransGen.single ⟨.inr (.inl ⟨v,m⟩),
      by simp [C,cuttingDependentLinks_aux_units],rfl,rfl⟩
  | @step u v a h n ih =>
    apply push v _ n
    exact Relation.ReflTransGen.tail ih ⟨.inr (.inr ⟨(u,v),h⟩),
      by simp [C,cuttingDependentLinks_aux_units],rfl,rfl⟩

omit [Fintype U] in
private theorem cuttingDependentLinks_aux_repr (C : Set (cuttingDependentLinks_aux_arcs D S))
    (unit : ∀ e ∈ C, (cuttingDependentLinks_aux_net D S A).capacity e = 1) :
    ∃ X ⊆ A, C = cuttingDependentLinks_aux_units D S X := by
  let X := A.filter (fun x ↦ Sum.inl x ∈ C)
  refine ⟨X,filter_subset _ _,Set.Subset.antisymm ?_ ?_⟩
  · intro e he
    have h := unit _ he
    rcases e with x|e
    · exact ⟨x,mem_filter.mpr ⟨by simpa [cuttingDependentLinks_aux_net] using h,he⟩,rfl⟩
    simp [cuttingDependentLinks_aux_net] at h
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_filter.mp hx).2

omit [Fintype U] [DecidableEq U] in
private theorem cuttingDependentLinks_aux_size (X : Finset U) :
    (cuttingDependentLinks_aux_units D S X).ncard = X.card := by
  rw [cuttingDependentLinks_aux_units,Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_coe_finset]

private def cuttingDependentLinks_aux_target (T : Finset U) : Set (Option (U × Bool)) :=
  (fun x ↦ some (x,true)) '' (T : Set U)

omit [Fintype U] in
private theorem cuttingDependentLinks_aux_cut (X : Finset U) (sub : X ⊆ A) :
    (cuttingDependentLinks_aux_net D S A).IsCut (cuttingDependentLinks_aux_target T)
      (cuttingDependentLinks_aux_units D S X) ↔ Cuts D S T X := by
  constructor
  · intro h x hx a
    exact h.2 _ ⟨x,hx,rfl⟩ ((cuttingDependentLinks_aux_access D S A X _).mpr a)
  intro c
  constructor
  · rintro _ ⟨x,m,rfl⟩
    simp [cuttingDependentLinks_aux_net,sub m]
  rintro _ ⟨x,m,rfl⟩ h
  exact c x m ((cuttingDependentLinks_aux_access D S A X _).mp h)

private theorem cuttingDependentLinks_aux_cover (k : ℕ)
    (lower : ∀ X ⊆ A, Cuts D S T X → k ≤ X.card) :
    ∃ Z ⊆ A, Z.card ≤ k+1 + (k+1)^2 ∧
      ∀ X ⊆ A, Essential D S T X → X.card ≤ k+1 → ∀ x ∈ X, ¬Access D S Z x := by
  let N := cuttingDependentLinks_aux_net D S A
  let U₀ := cuttingDependentLinks_aux_target T
  have hT : N.r ∉ U₀ := by rintro ⟨x,_,h⟩; contradiction
  have mc : (k : ℕ∞) ≤ N.mc U₀ := by
    refine le_iInf fun F ↦ le_iInf fun hF ↦ ?_
    by_cases c : N.cap F = ⊤
    · rw [c]; exact le_top
    let B := blockingSmallMinimalCuts_aux_rim N F
    have unit (e) (he : e ∈ B) : N.capacity e = 1 := by
      have le : N.capacity e ≤ N.cap F := by
        rw [blockingSmallMinimalCuts_aux_cap]
        exact single_le_sum (f := N.capacity) (fun _ _ ↦ bot_le) he
      exact (N.allowed e).resolve_right (lt_of_le_of_lt le (lt_top_iff_ne_top.mpr c)).ne
    have cut : N.IsCut U₀ B := by
      refine ⟨unit,fun v hv a ↦ Set.disjoint_left.mp hF.2 ?_ hv⟩
      clear hv
      induction a with
      | refl => exact hF.1
      | tail _ e ih =>
        obtain ⟨e,m,rfl,rfl⟩ := e
        exact by_contra fun n ↦ m (mem_filter.mpr ⟨mem_univ _,ih,n⟩)
    obtain ⟨X,sub,e⟩ := cuttingDependentLinks_aux_repr D S A B unit
    rw [e] at cut
    have le := lower X sub ((cuttingDependentLinks_aux_cut D S T A X sub).mp cut)
    have card := congrArg Set.ncard e
    rw [Set.ncard_coe_finset,cuttingDependentLinks_aux_size] at card
    rw [blockingSmallMinimalCuts_aux_cap,sum_congr rfl unit,sum_const,nsmul_eq_mul,mul_one]
    exact ENat.natCast_le_natCast.mpr (card.symm ▸ le)
  obtain ⟨O,size,unit,cover⟩ := blockingSmallMinimalCuts N U₀ hT (k+1)
  obtain ⟨Z,sub,rfl⟩ := cuttingDependentLinks_aux_repr D S A O unit
  rw [cuttingDependentLinks_aux_size] at size
  refine ⟨Z,sub,size.trans ?_,?_⟩
  · unfold Network.blockingBound
    split
    · rename_i le
      have m := ENat.toNat_le_toNat mc (lt_of_le_of_lt le (ENat.natCast_lt_top _)).ne
      rw [ENat.toNat_natCast] at m
      refine (sum_le_sum_of_subset (range_mono (show k + 1 - (N.mc U₀).toNat + 1 ≤ 2 by omega))).trans ?_
      simp [Finset.sum_range_succ]
    exact Nat.zero_le _
  intro X subX hX bound x hx a
  have min : Minimal (N.IsCut U₀) (cuttingDependentLinks_aux_units D S X) := by
    refine ⟨(cuttingDependentLinks_aux_cut D S T A X subX).mpr hX.1,?_⟩
    intro C cut inc
    obtain ⟨Y,subY,rfl⟩ := cuttingDependentLinks_aux_repr D S A C cut.1
    have le : Y ⊆ X := by
      intro y hy
      obtain ⟨u,hu,e⟩ := inc ⟨y,hy,rfl⟩
      exact (Sum.inl.inj e : u = y) ▸ hu
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨y,?_,rfl⟩
    by_contra n
    apply hX.2 y hy
    intro u hu acc
    apply (cuttingDependentLinks_aux_cut D S T A Y subY).mp cut u hu
    exact acc.shrink (fun z hz ↦ mem_erase.mpr ⟨fun e ↦ n (e ▸ hz),le hz⟩)
  have r := (cuttingDependentLinks_aux_access D S A Z x).mpr a
  have t := cover _ min (by rwa [cuttingDependentLinks_aux_size]) (.inl x) ⟨x,hx,rfl⟩
  cases r with
  | tail p e =>
    obtain ⟨u,m,eq,h⟩ := e
    rcases u with v|s|a
    · have e : v = x := (Prod.mk.inj (Option.some.inj h)).1
      subst v
      exact t.elim m (fun no ↦ no (eq.symm ▸ p))
    · simp [cuttingDependentLinks_aux_net] at h
    · simp [cuttingDependentLinks_aux_net] at h

omit [Fintype U] in
private theorem cuttingDependentLinks_aux_forced {X Z C : Finset U} {k : ℕ} {x y : U}
    (cs : C ⊆ A) (lower : ∀ X ⊆ A, Cuts D S T X → k ≤ X.card)
    (cover : ∀ W ⊆ A, Essential D S T W → W.card ≤ k+1 → ∀ x ∈ W, ¬Access D S Z x)
    (sub : Z ⊆ X) (ax : Access D S X x) (ay : Access D S X y)
    (cut : Cuts D S (insert x (insert y T)) C) (lim : C.card ≤ k+1) :
    ∃ w ∈ A, Dom D S X w x ∧ Dom D S X w y := by
  obtain ⟨W,le,ess⟩ := Equality.minimal (T := T) (C := C) (D := D) (S := S)
    (fun v hv ↦ cut v (mem_insert_of_mem (mem_insert_of_mem hv)))
  have safe := cover W (le.trans cs) ess ((card_le_card le).trans lim)
  have one : (C \ W).card ≤ 1 := by
    rw [card_sdiff_of_subset le]
    have := lower W (le.trans cs) ess.1
    omega
  have out : (C \ W).Nonempty := by
    by_contra empty
    have inc : C ⊆ W := fun i hi ↦ by_contra fun no ↦ empty ⟨i,mem_sdiff.mpr ⟨hi,no⟩⟩
    exact cut x (mem_insert_self ..) ((ax.shrink sub).avoid safe |>.shrink
      (inc.trans subset_union_right))
  obtain ⟨w,m⟩ := out
  have elim (v) (hv : v ∈ insert x (insert y T)) (reach : Access D S (insert w X) v) :
      False := by
    have a : Access D S (insert w X ∪ W) v :=
      reach.avoid (fun u hu acc ↦ safe u hu (acc.shrink (sub.trans (subset_insert ..))))
    apply cut v hv
    apply a.shrink
    intro i hi
    by_cases inside : i ∈ W
    · exact mem_union_right _ inside
    exact mem_union_left _ (mem_insert.mpr
      (Or.inl (card_le_one.mp one _ (mem_sdiff.mpr ⟨hi,inside⟩) _ m)))
  exact ⟨w,cs (sdiff_subset m),⟨ax,elim _ (mem_insert_self ..)⟩,ay,elim _ (mem_insert_of_mem (mem_insert_self ..))⟩

end

section

open Finset
open Equality (Dom Access Cuts topDom)
open private Equality.walk_of from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

private def cuttingDependentLinks_aux_ends {H : PortGraph V E R G} (U : Finset H.Link) :=
  U.image (fun e ↦ e.val.1) ∪ U.image (fun e ↦ e.val.2)

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

omit [Fintype V] [Fintype G] in
private theorem cuttingDependentLinks_aux_span (W : Submodule H.𝔽 (R → H.𝔽)) (U : Finset H.Link)
    (bad : ∀ e ∈ U, H.Bad W e.val.1 e.val.2) :
    ∃ Q : Submodule H.𝔽 (R → H.𝔽), W ≤ Q ∧
      (∀ x ∈ cuttingDependentLinks_aux_ends U, H.P.col x ∈ Q) ∧
      finrank H.𝔽 Q ≤ finrank H.𝔽 W + U.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp [cuttingDependentLinks_aux_ends],by simp⟩
  | @insert e U fresh ih =>
    obtain ⟨Q,sub,incl,size⟩ := ih (fun i m ↦ bad i (mem_insert_of_mem m))
    have dep : ¬ Equality.Independent Q (H.P.col e.val.1) (H.P.col e.val.2) :=
      fun h ↦ bad _ (mem_insert_self ..) (cuttingDependentLinks_aux_free _ _ _ (h.mono sub))
    obtain ⟨Z,le,left,right,u,eq⟩ := Equality.dependent dep
    refine ⟨Z,sub.trans le,?_,?_⟩
    · rw [cuttingDependentLinks_aux_ends,image_insert,image_insert,insert_union,union_insert]
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact left
      rcases mem_insert.mp m with rfl|m
      · exact right
      exact le (incl _ m)
    rw [card_insert_of_notMem fresh,eq,← add_assoc]
    exact (Equality.dim_sum _ _).trans (Nat.add_le_add size (Equality.finrank_span_singleton_le _))

private def cuttingDependentLinks_aux_nodes :
    Finset (WalkVertex V E R) := univ.image Sum.inl

private def cuttingDependentLinks_aux_obj (C : Finset (WalkVertex V E R)) :
    Finset (Node E R) := univ.filter (fun x ↦ Sum.inl x ∈ C)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem cuttingDependentLinks_aux_objcard (C : Finset (WalkVertex V E R)) :
    (cuttingDependentLinks_aux_obj C).card ≤ C.card :=
  card_le_card_of_injOn Sum.inl (fun _ h ↦ (mem_filter.mp h).2) Sum.inl_injective.injOn

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem cuttingDependentLinks_aux_cut_iff (Y : Finset (Node E R))
    (C : Finset (WalkVertex V E R)) (sub : C ⊆ cuttingDependentLinks_aux_nodes) :
    Cuts (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
        (Y.image Sum.inl) C ↔
      ∀ π, H.Path ((mate ∘ leaf) '' Set.univ) Y π → ∃ x ∈ nodes π, Sum.inl x ∈ C := by
  let : Fintype ↥(Set.univ : Set R) := @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance
  constructor
  · rintro cut π ⟨⟨ne,ch⟩,_,⟨_,⟨f,_,rfl⟩,s⟩,y,hy,t⟩
    by_contra! avoid
    apply cut _ (mem_image.mpr ⟨y,hy,rfl⟩)
    apply Equality.Access.of_walk (s := .inl (mate (leaf f)))
      (mem_image.mpr ⟨⟨f,Set.mem_univ _⟩,mem_univ _,rfl⟩)
    rw [List.head?_eq_some_head ne] at s
    rw [List.getLast?_eq_getLast_of_ne_nil ne] at t
    refine ⟨⟨π,ne,ch⟩,Option.some.inj s,Option.some.inj t,?_⟩
    intro v m c
    obtain ⟨x,_,rfl⟩ := mem_image.mp (sub c)
    exact avoid x m c
  intro hit v hv acc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨_,hs,w⟩ := Equality.walk_of acc
  obtain ⟨f,_,rfl⟩ := mem_image.mp hs
  obtain ⟨p,ps,pf,po⟩ := walkAvoiding_simple w
  obtain ⟨x,hx,xc⟩ := hit p.verts ⟨⟨p.nonempty,p.chain⟩,p.nodup,
    ⟨_,⟨f.val,f.property,rfl⟩,(List.head?_eq_some_head p.nonempty).trans (congrArg some ps)⟩,
    y,hy,(List.getLast?_eq_getLast_of_ne_nil p.nonempty).trans (congrArg some pf)⟩
  exact po _ hx xc

private theorem cuttingDependentLinks_aux_max (q : ℕ) (hq : H.PackingAtMost q)
    (ξ : ℕ) (Ξ : Submodule H.𝔽 (R → H.𝔽)) (hΞ : finrank H.𝔽 Ξ ≤ ξ)
    (U : Finset H.Link) (bad : ∀ e ∈ U, H.Bad Ξ e.val.1 e.val.2)
    (path : H.DisjointPaths ((mate ∘ leaf) '' Set.univ) (cuttingDependentLinks_aux_ends U)
      (2 * U.card)) : U.card ≤ ξ + q := by
  let Y := cuttingDependentLinks_aux_ends U
  have low := rankFromDisjointPaths H q hq Set.univ Y _ path
  obtain ⟨Q,_,incl,dim⟩ := cuttingDependentLinks_aux_span H Ξ U bad
  let : Fintype ↥(Y : Set (Node E R)) := @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance
  let P := H.P.submatrix id (Subtype.val : ↥(Y : Set _) → Node E R)
  have high : P.rank ≤ finrank H.𝔽 Q :=
    Submodule.finrank_mono (Equality.space_le P (fun i ↦ incl _ i.property))
  have l : 2 * U.card - q ≤ P.rank :=
    low.trans (P.rank_submatrix_le (Subtype.val : ↥(Set.univ : Set R) → R) id)
  omega

private abbrev cuttingDependentLinks_aux_dom (O : Set (Object E R)) :=
  Dom (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
    (differenceOfBoundedRank_aux_removed O)

private theorem cuttingDependentLinks_aux_augment (bad : H.Link → Prop) (L : Finset H.Link)
    (e : H.Link) (he : bad e) :
  let ends := cuttingDependentLinks_aux_ends (H := H)
  let U := (mate (E := E) ∘ leaf) '' (Set.univ : Set R)
  let F := univ.filter (fun L : Finset H.Link ↦ (∀ e ∈ L, bad e) ∧
    (ends L).card = 2 * L.card ∧ H.DisjointPaths U (ends L) (2 * L.card))
  (∀ i ∈ L, bad i) → (ends L).card = 2 * L.card →
  (∀ M ∈ F, M.card ≤ L.card) → e.val.1 ∉ ends L → e.val.2 ∉ ends L →
  ∃ C ⊆ cuttingDependentLinks_aux_nodes (V := V), Cuts (differenceOfBoundedRank_aux_graph H)
    (differenceOfBoundedRank_aux_sources Set.univ)
    (insert (.inl e.val.1) (insert (.inl e.val.2) ((ends L).image Sum.inl))) C ∧
      C.card ≤ 2 * L.card + 1 := by
  intro ends U F wrong count maximal out out'
  let x := e.val.1
  let y := e.val.2
  let D := differenceOfBoundedRank_aux_graph H
  let S : Finset (WalkVertex V E R) := differenceOfBoundedRank_aux_sources Set.univ
  let A : Finset (WalkVertex V E R) := cuttingDependentLinks_aux_nodes
  let T : Finset (WalkVertex V E R) := (ends L).image Sum.inl
  have ne : x ≠ y := fun h ↦ characterSumsOfPfaffians_aux_asymm H x y e.property
    (by have t : H.IsLink x y := e.property; rw [h] at t ⊢; exact t)
  have fresh : e ∉ L := fun h ↦ out (mem_union_left _ (mem_image_of_mem _ h))
  have eq : ends (insert e L) = insert x (insert y (ends L)) := by
    unfold ends
    rw [cuttingDependentLinks_aux_ends,image_insert,image_insert,insert_union,union_insert]
    rfl
  rcases mengerInWalkDigraph H U (ends (insert e L)) (2 * (insert e L).card)
    with more|⟨B,lim,hit⟩
  · have c : (ends (insert e L)).card = 2 * (insert e L).card := by
      rw [eq,card_insert_of_notMem (by simp only [mem_insert,not_or]; exact ⟨ne,out⟩),card_insert_of_notMem out',
        count,card_insert_of_notMem fresh]
      omega
    have l := maximal _ (mem_filter.mpr ⟨mem_univ _,fun i hi ↦ (mem_insert.mp hi).elim
      (fun t ↦ t ▸ he) (wrong i),c,more⟩)
    rw [card_insert_of_notMem fresh] at l
    omega
  let C : Finset (WalkVertex V E R) := B.toFinset.image Sum.inl
  have cs : C ⊆ A := image_mono _ (subset_univ _)
  have cut : Cuts D S (insert (.inl x) (insert (.inl y) T)) C := by
    rw [show insert (.inl x) (insert (.inl y) T) = (ends (insert e L)).image Sum.inl by
      rw [eq,image_insert,image_insert]]
    apply (cuttingDependentLinks_aux_cut_iff H _ C cs).mpr
    intro π h
    obtain ⟨z,hz,m⟩ := hit _ h
    exact ⟨z,m,mem_image.mpr ⟨z,Set.mem_toFinset.mpr hz,rfl⟩⟩
  have bound : C.card ≤ 2 * L.card + 1 := by
    rw [card_insert_of_notMem fresh,Set.ncard_eq_toFinset_card'] at lim
    exact card_image_le.trans (by omega)
  exact ⟨C,cs,cut,bound⟩

private theorem cuttingDependentLinks_aux_cost {a b t : ℕ} (h : a ≤ b)
    (l : t ≤ 2*a+1 + (2*a+1)^2) : 2*a+t ≤ 4*b^2+8*b+2 := by
  nlinarith [Nat.pow_le_pow_left h 2]

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem cuttingDependentLinks_aux_lower (L : Finset H.Link)
    (paths : H.DisjointPaths ((mate ∘ leaf) '' Set.univ) (cuttingDependentLinks_aux_ends L)
      (2 * L.card)) (C : Finset (WalkVertex V E R)) (cs : C ⊆ cuttingDependentLinks_aux_nodes)
    (hc : Cuts (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
      ((cuttingDependentLinks_aux_ends L).image Sum.inl) C) : 2 * L.card ≤ C.card := by
    obtain ⟨π,hπ,sep⟩ := paths
    choose x hx mx using fun i ↦ (cuttingDependentLinks_aux_cut_iff H _ C cs).mp hc _ (hπ i)
    rw [← Fintype.card_fin (2 * L.card),← card_univ]
    apply card_le_card_of_injOn (fun i ↦ Sum.inl (x i)) (fun i _ ↦ mx i)
    intro i _ j _ e
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) (hx i) ((Sum.inl.inj e : x i = x j).symm ▸ hx j)

omit [Fintype V] [Fintype G] [AddCommGroup G] in
private theorem cuttingDependentLinks_aux_include (Y : Finset (Node E R)) (Z : Finset (WalkVertex V E R))
    (zsub : Z ⊆ cuttingDependentLinks_aux_nodes)
    (O : Set (Object E R)) (h : ∀ x ∈ Y ∪ cuttingDependentLinks_aux_obj Z, x.1 ∈ O) :
    Z ⊆ differenceOfBoundedRank_aux_removed O ∧
      ∀ x ∈ Y, Sum.inl x ∈ differenceOfBoundedRank_aux_removed (V := V) O := by
  have inc (x) (hx : x ∈ Y ∪ cuttingDependentLinks_aux_obj Z) :
      Sum.inl x ∈ differenceOfBoundedRank_aux_removed (V := V) O :=
    Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨mem_univ _,h x hx⟩,rfl⟩
  refine ⟨?_,fun x m ↦ inc _ (mem_union_left _ m)⟩
  intro u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp (zsub hu)
  exact inc _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hu⟩))

omit [Fintype V] [Fintype G] [AddCommGroup G] in
private theorem cuttingDependentLinks_aux_objects (Y : Finset (Node E R)) (k d : ℕ)
    (count : Y.card = 2*k) (small : k ≤ d) (Z : Finset (WalkVertex V E R))
    (zsub : Z ⊆ cuttingDependentLinks_aux_nodes)
    (size : Z.card ≤ 2*k+1 + (2*k+1)^2) :
    ∃ O : Set (Object E R), O.ncard ≤ 4*d^2 + 8*d + 2 ∧
      Z ⊆ differenceOfBoundedRank_aux_removed O ∧
      ∀ x ∈ Y, Sum.inl x ∈ differenceOfBoundedRank_aux_removed (V := V) O := by
  let O := (Y ∪ cuttingDependentLinks_aux_obj Z).image Prod.fst
  refine ⟨O,?_,cuttingDependentLinks_aux_include Y Z zsub O
    (fun x hx ↦ mem_image_of_mem Prod.fst hx)⟩
  · rw [Set.ncard_coe_finset]
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [count]
    have l := (cuttingDependentLinks_aux_objcard Z).trans size
    exact cuttingDependentLinks_aux_cost small l

omit [Fintype G] [AddCommGroup G] in
private theorem cuttingDependentLinks_aux_shield (Y : Finset (Node E R)) (k d : ℕ)
    (count : Y.card = 2*k) (small : k ≤ d) :
  let D := differenceOfBoundedRank_aux_graph H
  let S : Finset (WalkVertex V E R) := differenceOfBoundedRank_aux_sources Set.univ
  let A : Finset (WalkVertex V E R) := cuttingDependentLinks_aux_nodes
  let T : Finset (WalkVertex V E R) := Y.image Sum.inl
  (∀ C ⊆ A, Cuts D S T C → 2*k ≤ C.card) →
  ∃ O : Set (Object E R), O.ncard ≤ 4*d^2 + 8*d + 2 ∧
    ∀ x y : Node E R, differenceOfBoundedRank_aux_reach H Set.univ O (.inl x) →
      differenceOfBoundedRank_aux_reach H Set.univ O (.inl y) →
      (x ∉ Y → y ∉ Y → ∃ C ⊆ A, Cuts D S (insert (.inl x) (insert (.inl y) T)) C ∧
        C.card ≤ 2*k+1) →
      ∃ w : Node E R, cuttingDependentLinks_aux_dom H O (.inl w) (.inl x) ∧
        cuttingDependentLinks_aux_dom H O (.inl w) (.inl y) := by
  intro D S A T lower
  obtain ⟨Z,zsub,size,cover⟩ := cuttingDependentLinks_aux_cover D S T A _ lower
  obtain ⟨O,cost,zle,inc⟩ := cuttingDependentLinks_aux_objects Y k d count small Z zsub size
  refine ⟨O,cost,?_⟩
  intro x y ax ay get
  have out : x ∉ Y := fun h ↦ ax.out (inc x h)
  have out' : y ∉ Y := fun h ↦ ay.out (inc y h)
  obtain ⟨C,cs,cut,bound⟩ := get out out'
  obtain ⟨u,hu,a,b⟩ := cuttingDependentLinks_aux_forced D S T A cs lower cover zle ax ay cut bound
  obtain ⟨w,_,rfl⟩ := mem_image.mp hu
  exact ⟨w,a,b⟩

private theorem cuttingDependentLinks_aux_first (q : ℕ) (hq : H.PackingAtMost q)
    (ξ : ℕ) (Ξ : Submodule H.𝔽 (R → H.𝔽)) (hΞ : finrank H.𝔽 Ξ ≤ ξ)
    (bad : H.Link → Prop) (hb : ∀ e, bad e → H.Bad Ξ e.val.1 e.val.2) :
    ∃ O : Set (Object E R), O.ncard ≤ 4 * (ξ + q) ^ 2 + 8 * (ξ + q) + 2 ∧
      ∀ e, bad e → differenceOfBoundedRank_aux_reach H Set.univ O (.inl e.val.1) →
        differenceOfBoundedRank_aux_reach H Set.univ O (.inl e.val.2) →
        ∃ w : Node E R, cuttingDependentLinks_aux_dom H O (.inl w) (.inl e.val.1) ∧
          cuttingDependentLinks_aux_dom H O (.inl w) (.inl e.val.2) := by
  let ends := cuttingDependentLinks_aux_ends (H := H)
  let U := (mate (E := E) ∘ leaf) '' (Set.univ : Set R)
  let F := univ.filter (fun L : Finset H.Link ↦ (∀ e ∈ L, bad e) ∧
    (ends L).card = 2 * L.card ∧ H.DisjointPaths U (ends L) (2 * L.card))
  have non : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [ends,cuttingDependentLinks_aux_ends],?_⟩⟩
    simp only [card_empty,mul_zero]
    exact ⟨fun _ ↦ [],fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  obtain ⟨L,m,maximal⟩ := exists_max_image F card non
  obtain ⟨_,wrong,count,paths⟩ := mem_filter.mp m
  have small := cuttingDependentLinks_aux_max H q hq ξ Ξ hΞ L (fun e a ↦ hb e (wrong e a)) paths
  obtain ⟨O,size,guard⟩ := cuttingDependentLinks_aux_shield H (ends L) L.card (ξ + q)
    count small (cuttingDependentLinks_aux_lower H L paths)
  exact ⟨O,size,fun e he ax ay ↦ guard _ _ ax ay
    (cuttingDependentLinks_aux_augment H bad L e he wrong count maximal)⟩

omit [Fintype E] [Fintype R] [Fintype V] [Fintype G] [AddCommGroup G] in
private theorem cuttingDependentLinks_aux_pack [Fintype I] (q : ℕ) (hq : H.PackingAtMost q)
    (X : I → Set V) (bad : ∀ i, H.UnbalancedIn (X i)) (F : I → Finset I)
    (lim : ∀ i, (F i).card ≤ 3)
    (dis : ∀ i j, i ≠ j → j ∉ F i → i ∉ F j → Disjoint (X i) (X j)) :
    Fintype.card I ≤ 7*q := by
  by_contra! lt
  rw [mul_comm] at lt
  have small (A : Finset I) (ne : A.Nonempty) :
      ∃ i ∈ A, (A.filter (fun j ↦ i ∈ F j)).card ≤ 3 := by
    apply exists_le_of_sum_le ne
    calc
      _ = ∑ i ∈ A, ∑ j ∈ A, if i ∈ F j then 1 else 0 := by simp
      _ = ∑ j ∈ A, ∑ i ∈ A, if i ∈ F j then 1 else 0 := sum_comm
      _ ≤ ∑ _j ∈ A, 3 := by
        apply sum_le_sum
        intro j _
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact (card_le_card fun _ h ↦ (mem_filter.mp h).2).trans (lim j)
  obtain ⟨e,g⟩ := cuttingDependentLinks_aux_greedy q 7 F (by
    intro A ne
    obtain ⟨i,m,h⟩ := small A ne
    refine ⟨i,m,insert i (F i ∪ A.filter fun j ↦ i ∈ F j),?_,mem_insert_self ..,?_⟩
    · exact (card_insert_le ..).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add (lim i) h)) _)
    intro j hj n
    simp [hj] at n
    tauto) lt
  choose C u sub using fun i ↦ bad (e i)
  exact hq ⟨C,u,fun i j ne ↦ (dis _ _ (fun h ↦ ne (e.injective h))
    (g ne) (g ne.symm)).mono (sub i) (sub j)⟩

variable (O : Set (Object E R)) (W : Finset (WalkVertex V E R))

private abbrev cuttingDependentLinks_aux_top :=
  topDom (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
    (differenceOfBoundedRank_aux_removed O) W

private def cuttingDependentLinks_aux_touch (L : List (WalkVertex V E R)) (b : WalkVertex V E R) :=
  ∃ u ∈ L, cuttingDependentLinks_aux_dom H O b (starVertex u)

private structure cuttingDependentLinks_aux_arm (w x : WalkVertex V E R)
    (L : List (WalkVertex V E R)) : Prop where
  dom : ∀ u ∈ L, cuttingDependentLinks_aux_dom H O w u
  head : L.head? = some w
  last : L.getLast? = some x
  chain : L.IsChain H.Arc
  blocked : ∀ b, starVertex b ∉ L → cuttingDependentLinks_aux_touch H O L b →
    ¬ Access (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
      (insert b (differenceOfBoundedRank_aux_removed O)) (starVertex x)
  unique : ∀ b ∈ cuttingDependentLinks_aux_top H O W, ∀ c ∈ cuttingDependentLinks_aux_top H O W,
    starVertex b ∉ L → starVertex c ∉ L → cuttingDependentLinks_aux_touch H O L b →
      cuttingDependentLinks_aux_touch H O L c → b = c

variable {H O W}

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem cuttingDependentLinks_aux_arms (W : Finset (WalkVertex V E R))
    {w x : WalkVertex V E R} (h : cuttingDependentLinks_aux_dom H O w x) :
    ∃ L, cuttingDependentLinks_aux_arm H O W w x L := by
  have base (d : cuttingDependentLinks_aux_dom H O w w) :
      cuttingDependentLinks_aux_arm H O W w w [w] := by
    refine ⟨by simpa, rfl,rfl,by simp,?_,?_⟩
    · rintro b _ ⟨u,m,r⟩
      rw [List.mem_singleton.mp m] at r
      exact r.2
    rintro b mb c mc _ _ ⟨u,m,r⟩ ⟨v,n,t⟩
    rw [List.mem_singleton.mp m] at r
    rw [List.mem_singleton.mp n] at t
    exact Equality.topDom_unique mb mc r t
  have p := h.1
  induction p with
  | @start x s out =>
    by_cases eq : x = w
    · subst x; exact ⟨_,base h⟩
    exact (h.2 (.start s (by simp [eq,out]))).elim
  | @step x y p e _ ih =>
    by_cases eq : y = w
    · subst y; exact ⟨_,base h⟩
    obtain ⟨A,a⟩ := ih (Equality.Dom.prev h p e eq)
    have backward (b) (no : starVertex b ∉ A)
        (contact : cuttingDependentLinks_aux_touch H O A b) :
        ¬Access (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources Set.univ)
          (insert b (differenceOfBoundedRank_aux_removed O)) (starVertex y) := by
      intro r
      apply a.blocked b no contact
      refine .step r (walkDigraph_aux_arc H _ _ e) ?_
      intro m
      rcases mem_insert.mp m with t|hit
      · exact no (by rw [← t,walkDigraph_aux_star]; exact List.mem_of_getLast? a.last)
      have good := (differenceOfBoundedRank_aux_out O _).mp p.out
      apply (differenceOfBoundedRank_aux_out O _).mpr _ hit
      cases x <;> exact good
    have ne : A ≠ [] := by intro m; have := a.last; simp [m] at this
    have mem (z) : z ∈ A ++ [y] ↔ z = y ∨ z ∈ A := by simp [or_comm]
    refine ⟨A ++ [y],?_,by rw [List.head?_append_of_ne_nil _ ne,a.head],by simp,?_,?_,?_⟩
    · intro z hz
      rcases (mem _).mp hz with rfl | m
      · exact h
      exact a.dom z m
    · rw [List.isChain_append]
      refine ⟨a.chain,by simp,?_⟩
      simpa [a.last] using (show H.Arc x y from e)
    · rintro b no ⟨u,m,r⟩
      rcases (mem _).mp m with rfl|m
      · exact r.2
      exact backward b (mt (List.mem_append_left _) no) ⟨u,m,r⟩
    rintro b mb c mc nb nc ⟨u,m,r⟩ ⟨v,n,t⟩
    have no := mt (List.mem_append_left _) nb
    have none := mt (List.mem_append_left _) nc
    rcases (mem _).mp m with rfl|mu <;> rcases (mem _).mp n with rfl|nv
    · exact Equality.topDom_unique mb mc r t
    · exact Equality.topDom_unique mb mc r ⟨r.1,backward c none ⟨_,nv,t⟩⟩
    · exact Equality.topDom_unique mb mc ⟨t.1,backward b no ⟨_,mu,r⟩⟩ t
    exact a.unique _ mb _ mc no none ⟨u,mu,r⟩ ⟨v,nv,t⟩

private def cuttingDependentLinks_aux_site (H : PortGraph V E R G) (e : H.Link) : Set V :=
  {v | H.Transition e.val.1 e.val.2 ∧ H.vertex e.val.1 = v}

private theorem cuttingDependentLinks_aux_join {x w : WalkVertex V E R}
    {A B : List (WalkVertex V E R)} (l : A.head? = some w) (r : B.head? = some w)
    (a : A.IsChain H.Arc) (b : B.IsChain H.Arc)
    (i : A.getLast? = some x) (j : B.getLast? = some (starVertex x))
    {X : Set V} (le : visited A ⊆ X) (ri : visited B ⊆ X) : H.UnbalancedIn X := by
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp l
  obtain ⟨M,rfl⟩ := List.head?_eq_some_iff.mp r
  let π := L.reverse ++ [w] ++ M
  have c : π.IsChain (fun u v ↦ H.Arc u v ∨ H.Arc v u) := by
    have ca : (L.reverse ++ [w]).IsChain (fun u v ↦ H.Arc u v ∨ H.Arc v u) := by
      rw [← List.reverse_cons,List.isChain_reverse]
      exact a.imp fun _ _ e ↦ Or.inr e
    exact ca.append_overlap (l₁ := L.reverse) (l₂ := [w]) (l₃ := M)
      (b.imp fun _ _ e ↦ Or.inl e) (by simp)
  have head : π.head? = some x := by
    rw [show π = (w :: L).reverse ++ M by simp [π],List.head?_append_of_ne_nil _ (by simp),
      List.head?_reverse,i]
  have last : π.getLast? = some (starVertex x) := by
    rw [show π = L.reverse ++ w :: M by simp [π],List.getLast?_append_of_ne_nil _ (by simp),j]
  obtain ⟨C,u,sub⟩ := (unbalancedClosedWalks H).2.2 x π head last c
  refine ⟨C,u,sub.trans ?_⟩
  rintro v ⟨s,m⟩
  simp only [π,List.mem_append,List.mem_reverse,List.mem_singleton] at m
  rcases m with (m|m)|m
  · exact le ⟨s,List.mem_cons_of_mem _ m⟩
  · exact le ⟨s,List.mem_cons.mpr (Or.inl m)⟩
  exact ri ⟨s,List.mem_cons_of_mem _ m⟩

private theorem cuttingDependentLinks_aux_negative {w : WalkVertex V E R} (e : H.Link)
    {A B : List (WalkVertex V E R)}
    (l : cuttingDependentLinks_aux_arm H O W w (.inl e.val.1) A)
    (r : cuttingDependentLinks_aux_arm H O W w (.inl e.val.2) B) :
    H.UnbalancedIn (visited A ∪ visited B ∪ cuttingDependentLinks_aux_site H e) := by
  by_cases t : H.Transition e.val.1 e.val.2
  · let u : WalkVertex V E R := .inr (H.vertex e.val.1,-H.sign e.val.1)
    have v : starVertex u = .inr (H.vertex e.val.2,-H.sign e.val.2) := by
      simp [u,starVertex,SignedGraph.mate,t.1.2.2.1,t.1.2.2.2]
    have ext (L : List (WalkVertex V E R)) (x : Node E R) (h : IsEnd x)
        (c : L.IsChain H.Arc) (last : L.getLast? = some (.inl x)) :
        (L ++ [Sum.inr (H.vertex x,-H.sign x)]).IsChain H.Arc := by
      rw [List.isChain_append]
      exact ⟨c,by simp,by simp [last,walkDigraph_aux_out,h]⟩
    refine cuttingDependentLinks_aux_join (H := H) (A := A ++ [u]) (B := B ++ [starVertex u])
      (w := w) (x := u) ?_ ?_ (ext A _ t.1.1 l.chain l.last)
      (by rw [v]; exact ext B _ t.1.2.1 r.chain r.last) (by simp) (by simp) ?_ ?_
    · rw [List.head?_append_of_ne_nil _ (by intro h; have := l.head; simp [h] at this),l.head]
    · rw [List.head?_append_of_ne_nil _ (by intro h; have := r.head; simp [h] at this),r.head]
    · rintro z ⟨s,m⟩
      rcases List.mem_append.mp m with m|m
      · exact Or.inl (Or.inl ⟨s,m⟩)
      exact Or.inr ⟨t,(Prod.mk.inj (Sum.inr.inj (List.mem_singleton.mp m))).1.symm⟩
    rintro z ⟨s,m⟩
    rcases List.mem_append.mp m with m|m
    · exact Or.inl (Or.inr ⟨s,m⟩)
    exact Or.inr ⟨t,(Prod.mk.inj (Sum.inr.inj (List.mem_singleton.mp m))).1.symm⟩
  have y := (e.property.resolve_right t).2
  exact cuttingDependentLinks_aux_join l.head r.head l.chain r.chain l.last
    (r.last.trans (congrArg (fun x ↦ some (Sum.inl x)) y))
    (Set.subset_union_left.trans Set.subset_union_left)
    (Set.subset_union_right.trans Set.subset_union_left)

omit [AddCommGroup G] [Fintype V] [Fintype G] in
private theorem cuttingDependentLinks_aux_extra {w z : WalkVertex V E R}
    (e : H.Link) (mw : w ∈ cuttingDependentLinks_aux_top H O W)
    (mz : z ∈ cuttingDependentLinks_aux_top H O W)
    (l : cuttingDependentLinks_aux_dom H O w (.inl e.val.1))
    (r : cuttingDependentLinks_aux_dom H O w (.inl e.val.2))
    {v : V} (hv : v ∈ cuttingDependentLinks_aux_site H e)
    (obj : z ∈ cuttingDependentLinks_aux_nodes) (s : ℤˣ)
    (d : cuttingDependentLinks_aux_dom H O z (.inr (v,s))) : w = z := by
  obtain ⟨t,rfl⟩ := hv
  have n : (Sum.inr (H.vertex e.val.1,s) : WalkVertex V E R) ≠ z := by
    obtain ⟨_,_,rfl⟩ := mem_image.mp obj
    exact nofun
  rcases Int.units_eq_one_or s with hs|hs
  · have a : H.Arc (.inl e.val.2) (.inr (H.vertex e.val.1,s)) :=
      (walkDigraph_aux_out H _ _).mpr ⟨t.1.2.1,by rw [t.1.2.2.1,← t.1.2.2.2,t.2,hs]⟩
    exact Equality.topDom_unique mw mz r (d.prev r.1 a n)
  have a : H.Arc (.inl e.val.1) (.inr (H.vertex e.val.1,s)) :=
    (walkDigraph_aux_out H _ _).mpr ⟨t.1.1,by rw [t.2,hs]⟩
  exact Equality.topDom_unique mw mz l (d.prev l.1 a n)

private theorem cuttingDependentLinks_aux_count [Fintype I] (q : ℕ) (hq : H.PackingAtMost q)
    (w : I → WalkVertex V E R) (e : I → H.Link)
    (mw : ∀ i, w i ∈ cuttingDependentLinks_aux_top H O W)
    (obj : ∀ i, w i ∈ cuttingDependentLinks_aux_nodes)
    (inj : Function.Injective w)
    (sep : ∀ i j, i ≠ j → Disjoint (cuttingDependentLinks_aux_site H (e i))
      (cuttingDependentLinks_aux_site H (e j)))
    (dl : ∀ i, cuttingDependentLinks_aux_dom H O (w i) (.inl (e i).val.1))
    (dr : ∀ i, cuttingDependentLinks_aux_dom H O (w i) (.inl (e i).val.2)) :
    Fintype.card I ≤ 7*q := by
  choose A l using fun i ↦ cuttingDependentLinks_aux_arms W (dl i)
  choose B r using fun i ↦ cuttingDependentLinks_aux_arms W (dr i)
  let X := fun i ↦ visited (A i) ∪ visited (B i) ∪ cuttingDependentLinks_aux_site H (e i)
  let hit := fun L ↦ univ.filter fun j ↦
    starVertex (w j) ∉ L ∧ cuttingDependentLinks_aux_touch H O L (w j)
  let root := fun i ↦ univ.filter fun j ↦ cuttingDependentLinks_aux_dom H O (w j) (starVertex (w i))
  let F := fun i ↦ root i ∪ (hit (A i) ∪ hit (B i))
  have light {u x L} (a : cuttingDependentLinks_aux_arm H O W u x L) : (hit L).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,ni,ti⟩ := mem_filter.mp hi
    obtain ⟨_,nj,tj⟩ := mem_filter.mp hj
    exact inj (a.unique _ (mw i) _ (mw j) ni nj ti tj)
  have small (i) : (F i).card ≤ 3 := by
    have single : (root i).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb ↦ inj (Equality.topDom_unique (mw a) (mw b)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)
    exact (card_union_le _ _).trans (Nat.add_le_add single
      ((card_union_le _ _).trans (Nat.add_le_add (light (l i)) (light (r i)))))
  have dom (i u) (m : u ∈ A i ∨ u ∈ B i) : cuttingDependentLinks_aux_dom H O (w i) u :=
    m.elim ((l i).dom _) ((r i).dom _)
  have common {v i j} (hi : v ∈ X i) (hj : v ∈ X j) (ne : i ≠ j) :
      ∃ s, Sum.inr (v,s) ∈ A i ∨ Sum.inr (v,s) ∈ B i := by
    rcases hi with (⟨s,m⟩|⟨s,m⟩)|m
    · exact ⟨s,Or.inl m⟩
    · exact ⟨s,Or.inr m⟩
    exfalso
    have no := cuttingDependentLinks_aux_extra (e i) (mw i) (mw j) (dl i) (dr i) m (obj j)
    rcases hj with (⟨s,h⟩|⟨s,h⟩)|h
    · exact ne (inj (no s ((l j).dom _ h)))
    · exact ne (inj (no s ((r j).dom _ h)))
    exact Set.disjoint_left.mp (sep i j ne) m h
  refine cuttingDependentLinks_aux_pack H q hq X
    (fun i ↦ cuttingDependentLinks_aux_negative (e i) (l i) (r i)) F small ?_
  intro i j ne ni nj
  apply Set.disjoint_left.mpr
  intro v hi hj
  obtain ⟨s,hs⟩ := common hi hj ne
  obtain ⟨t,ht⟩ := common hj hi ne.symm
  have diff : s ≠ t := by
    intro eq
    subst t
    exact ne (inj (Equality.topDom_unique (mw i) (mw j) (dom i _ hs) (dom j _ ht)))
  have eq : t = -s := by
    rcases Int.units_eq_one_or s with a|a <;> rcases Int.units_eq_one_or t with b|b <;>
      rw [a,b] at diff ⊢ <;> simp_all only [neg_neg,ne_eq,not_true_eq_false]
  have opp : cuttingDependentLinks_aux_dom H O (w j) (starVertex (.inr (v,s))) := by
    subst t
    exact dom j _ ht
  have no : ¬ (starVertex (w j) ∈ A i ∨ starVertex (w j) ∈ B i) :=
    fun m ↦ nj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,dom i _ m⟩))
  apply ni
  refine mem_union_right _ ?_
  rcases hs with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun a ↦ no (.inl a),_,h,opp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun a ↦ no (.inr a),_,h,opp⟩)

omit [Fintype V] in
private theorem cuttingDependentLinks_aux_select [Fintype I] (P : I → Prop) (f : I → J)
    (U : I → Set V) :
    ∃ T : Finset I, (∀ i ∈ T, P i) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ≠ f j ∧ Disjoint (U i) (U j)) ∧
      ∀ i, P i → ∃ j ∈ T, f i = f j ∨ ¬ Disjoint (U i) (U j) := by
  let good := fun T : Finset I ↦ (∀ i ∈ T, P i) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ≠ f j ∧ Disjoint (U i) (U j)
  have non : (univ.filter good).Nonempty := ⟨∅,by simp [good]⟩
  obtain ⟨T,m,large⟩ := exists_max_image _ card non
  obtain ⟨p,q⟩ := (mem_filter.mp m).2
  refine ⟨T,p,q,?_⟩
  intro i hi
  by_contra! no
  have out : i ∉ T := fun h ↦ (no i h).1 rfl
  have g : good (insert i T) := by
    refine ⟨by simpa using And.intro hi p,?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with e|mx
    · subst x
      exact no _ ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with e|my
    · subst y
      exact ⟨(no _ mx).1.symm,(no _ mx).2.symm⟩
    exact q x mx y my ne
  exact (card_lt_card (ssubset_insert out)).not_ge (large _ (mem_filter.mpr ⟨mem_univ _,g⟩))

variable (H)

private theorem cuttingDependentLinks_aux_finish (q : ℕ) (hq : H.PackingAtMost q)
    (ξ : ℕ) (Ξ : Submodule H.𝔽 (R → H.𝔽)) (hΞ : finrank H.𝔽 Ξ ≤ ξ)
    (bad : H.Link → Prop) (hb : ∀ e, bad e → H.Bad Ξ e.val.1 e.val.2) :
    ∃ (O : Set (Object E R)) (X : Set V), O.ncard ≤ cLink ξ q ∧ X.ncard ≤ 7*q ∧
      (∀ v ∈ X, ∃ e, bad e ∧ v ∈ cuttingDependentLinks_aux_site H e) ∧
      ∀ e, bad e → differenceOfBoundedRank_aux_reach H Set.univ (O ∪ H.atVertices X) (.inl e.val.1) →
        differenceOfBoundedRank_aux_reach H Set.univ (O ∪ H.atVertices X) (.inl e.val.2) → False := by
  obtain ⟨O,size,guard⟩ := cuttingDependentLinks_aux_first H q hq ξ Ξ hΞ bad hb
  let D := cuttingDependentLinks_aux_dom H O
  let ok := fun (w : WalkVertex V E R) (e : H.Link) ↦
    bad e ∧ D w (.inl e.val.1) ∧ D w (.inl e.val.2)
  let W := (cuttingDependentLinks_aux_nodes (E := E) (R := R) (V := V)).filter fun w ↦ ∃ e, ok w e
  let T := cuttingDependentLinks_aux_top H O W
  let P := fun i : Node E R × H.Link ↦ Sum.inl i.1 ∈ T ∧ ok (.inl i.1) i.2
  obtain ⟨M,hM,pair,maximal⟩ := cuttingDependentLinks_aux_select P Prod.fst
    (fun i ↦ cuttingDependentLinks_aux_site H i.2)
  let w := fun i : M ↦ (Sum.inl i.val.1 : WalkVertex V E R)
  let e := fun i : M ↦ i.val.2
  have top (i) : w i ∈ T := (hM _ i.property).1
  have good (i) : ok (w i) (e i) := (hM _ i.property).2
  have sep (i j : M) (ne : i ≠ j) := pair _ i.property _ j.property (fun h ↦ ne (Subtype.ext h))
  have few : Fintype.card M ≤ 7*q := cuttingDependentLinks_aux_count q hq w e top
    (fun i ↦ (mem_filter.mp (Equality.mem_topDom.mp (top i)).1).1)
    (fun i j h ↦ by_contra fun n ↦ (sep i j n).1 (Sum.inl.inj h))
    (fun i j n ↦ (sep i j n).2) (fun i ↦ (good i).2.1) (fun i ↦ (good i).2.2)
  let O' := O ∪ Set.range (fun i : M ↦ i.val.1.1)
  let X := {v | ∃ i, v ∈ cuttingDependentLinks_aux_site H (e i)}
  have sub : X ⊆ Set.range (fun i : M ↦ H.vertex (e i).val.1) := by
    rintro v ⟨i,t,eq⟩
    exact ⟨i,eq⟩
  have range {B : Type} (f : M → B) : (Set.range f).ncard ≤ 7*q := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by simpa using few)
  refine ⟨O',X,?_,(Set.ncard_le_ncard sub).trans (range _),?_,?_⟩
  · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size (range _))
  · rintro v ⟨i,m⟩
    exact ⟨e i,(good i).1,m⟩
  intro a ha l r
  have inc : differenceOfBoundedRank_aux_removed (V := V) O ⊆
      differenceOfBoundedRank_aux_removed (O' ∪ H.atVertices X) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact by_contra fun n ↦ (differenceOfBoundedRank_aux_out _ _).mp n (Or.inl (Or.inl (mem_filter.mp hu).2))
  obtain ⟨x,dx,dy⟩ := guard a ha (l.shrink inc) (r.shrink inc)
  have mx : Sum.inl x ∈ W := mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,a,ha,dx,dy⟩
  obtain ⟨z,hz,dz⟩ := Equality.topDom_covers mx dx.root
  obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp (Equality.mem_topDom.mp hz).1).1
  obtain ⟨j,mj,cover⟩ := maximal (y,a) ⟨hz,ha,dz.trans dx,dz.trans dy⟩
  rcases cover with same|meet
  · apply (dz.trans dx).2
    apply l.shrink
    apply insert_subset _ inc
    exact by_contra fun n ↦ (differenceOfBoundedRank_aux_out _ _).mp n (Or.inl (Or.inr
      ⟨⟨j,mj⟩,congrArg Prod.fst same.symm⟩))
  obtain ⟨v,⟨t,eq⟩,m⟩ := Set.not_disjoint_iff.mp meet
  have hv : H.vertex a.val.1 ∈ X := ⟨⟨j,mj⟩,eq.symm ▸ m⟩
  exact (differenceOfBoundedRank_aux_out _ _).mp l.out (Or.inr ⟨a.val.1.2,t.1.1,hv⟩)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem cuttingDependentLinks_aux_both (O : Set (Object E R))
    {w : List (Node E R)} (h : H.Survives O w) (x : Node E R) (m : x ∈ w) :
    differenceOfBoundedRank_aux_reach H Set.univ O (.inl x) ∧
    differenceOfBoundedRank_aux_reach H Set.univ O (.inl (mate x)) := by
  obtain ⟨f,hf⟩ := h.1.1
  obtain ⟨g,hg⟩ := h.1.2.1
  obtain ⟨l,r⟩ := differenceOfBoundedRank_aux_both H Set.univ _ h hf hg
  exact ⟨l (Set.mem_univ _) _ m,r (Set.mem_univ _) _ m⟩

end

/-- Proposition I.15 (Cutting dependent links). Deleting at most cLink ξ q objects ensures that
no port walk traverses an object whose baseline is bad. A separate deletion of at most cLink ξ q
objects and at most 7q vertices ensures that no port walk turns at a bad transition. -/
theorem cuttingDependentLinks [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q)
    (ξ : ℕ) (Ξ : Submodule H.𝔽 (R → H.𝔽)) (hΞ : finrank H.𝔽 Ξ ≤ ξ) :
    (∃ O : Set (Object E R), O.ncard ≤ cLink ξ q ∧ ∀ w, H.Survives O w →
      ∀ o, Traverses w o → ¬ H.Bad Ξ (o, false) (o, true)) ∧
    (∃ (O : Set (Object E R)) (X : Set V), O.ncard ≤ cLink ξ q ∧ X.ncard ≤ 7 * q ∧
      ∀ w, H.Survives (O ∪ H.atVertices X) w →
        ∀ x y, H.Transition x y → Turns w x y → ¬ H.Bad Ξ x y) := by
  constructor
  · let bad := fun a : H.Link ↦ H.Bad Ξ a.val.1 a.val.2 ∧ ¬H.Transition a.val.1 a.val.2
    obtain ⟨O,X,size,_,sites,out⟩ := cuttingDependentLinks_aux_finish H q hq ξ Ξ hΞ bad (fun _ h ↦ h.1)
    have xe : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      obtain ⟨e,h,t,_⟩ := sites v hv
      exact h.2 t)
    have a : H.atVertices X = ∅ := by
      ext o
      simp [xe,atVertices]
    rw [a,Set.union_empty] at out
    refine ⟨O,size,?_⟩
    rintro w hw o ⟨⟨p,b⟩,m,rfl⟩ dep
    have h := cuttingDependentLinks_aux_both H O hw _ m
    apply out (matchings_aux_base H p) ⟨dep,fun t ↦ (characterSumsOfPfaffians_aux_end H (p,false)).1 t.1⟩
    · cases b
      · exact h.1
      exact h.2
    cases b
    · exact h.2
    exact h.1
  let bad := fun a : H.Link ↦ H.Bad Ξ a.val.1 a.val.2 ∧ H.Transition a.val.1 a.val.2
  obtain ⟨O,X,size,few,_,out⟩ := cuttingDependentLinks_aux_finish H q hq ξ Ξ hΞ bad (fun _ h ↦ h.1)
  refine ⟨O,X,size,few,?_⟩
  intro w hw x y t turn dep
  have both := cuttingDependentLinks_aux_both H _ hw
  apply out ⟨(x,y),Or.inr t⟩ ⟨dep,t⟩
  · rcases turn with h|h
    · exact (both x (h.subset (by simp))).1
    have a := (both (mate x) (h.subset (by simp))).2
    rw [walkDigraph_aux_mate] at a
    exact a
  rcases turn with h|h
  · have a := (both (mate y) (h.subset (by simp))).2
    rw [walkDigraph_aux_mate] at a
    exact a
  exact (both y (h.subset (by simp))).1

end GroupOptimization.DeltaModularIP.Cut
end
