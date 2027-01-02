import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffiansHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalksHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WalkDigraph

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

section

variable (H : PortGraph V E R G)

private theorem rankFromDisjointPaths_aux_diff {x y : Node E R} (h : H.Transition x y) :
    x.1 ≠ y.1 := by
  intro e
  have same : y = x ∨ y = mate x := by
    rcases x with ⟨o,b⟩
    rcases y with ⟨p,c⟩
    change o = p at e
    subst p
    cases b <;> cases c <;> simp [mate]
  rcases same with rfl|rfl
  · exact characterSumsOfPfaffians_aux_asymm H _ _ (.inr h) (.inr h)
  exact (characterSumsOfPfaffians_aux_end H x).1 h.1

private def rankFromDisjointPaths_aux_dart (a : H.transitions) : Dart (Object E R) where
  tail := a.val.val.1
  head := mate a.val.val.2
  diff := rankFromDisjointPaths_aux_diff H (y := a.val.val.2) a.property

private theorem rankFromDisjointPaths_aux_step (x y : Node E R) :
    (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H)).Adj x y ↔
      H.Turn x (mate y) := by
  constructor
  · rintro ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · change H.Turn a.val.val.1 (mate (mate a.val.val.2))
      rw [walkDigraph_aux_mate]
      exact a.property.1
    change H.Turn (mate (mate a.val.val.2)) (mate (mate a.val.val.1))
    rw [walkDigraph_aux_mate,walkDigraph_aux_mate]
    have t := a.property.1
    exact ⟨t.2.1,t.1,t.2.2.1.symm,by rw [t.2.2.2,neg_neg]⟩
  intro t
  rcases Int.units_eq_one_or (H.sign x) with hx|hx
  · have h : H.Transition x (mate y) := ⟨t,hx⟩
    exact ⟨⟨⟨(x,mate y),Or.inr h⟩,h⟩,Or.inl ⟨rfl,(walkDigraph_aux_mate y).symm⟩⟩
  have h : H.Transition (mate y) x :=
    ⟨⟨t.2.1,t.1,t.2.2.1.symm,by rw [t.2.2.2,neg_neg]⟩,by rw [← neg_inj,← t.2.2.2,hx]⟩
  exact ⟨⟨⟨(mate y,x),Or.inr h⟩,h⟩,
    Or.inr ⟨(walkDigraph_aux_mate x).symm,(walkDigraph_aux_mate y).symm⟩⟩

private def rankFromDisjointPaths_aux_sites (S : Finset (Node E R)) : Set V :=
  {v | ∃ x ∈ S, ∃ y ∈ S, H.Transition x y ∧ H.vertex x = v}

private theorem rankFromDisjointPaths_aux_neg (S : Finset (Node E R))
    (h : Flexible (Edge (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H))) S) :
    H.UnbalancedIn (rankFromDisjointPaths_aux_sites H S) := by
  by_contra no
  obtain ⟨s,c,flip,endc⟩ := unbalancedClosedWalks_aux_colors H _ no
  apply (Nat.not_even_iff_odd.mpr h.2.1)
  apply h.2.2.1.even_of_coloring (fun x ↦ if c x = 1 then 1 else 0)
  intro x hx y hy e
  have flip' : c y = -c x := by
    rcases e with rfl|e
    · exact flip x
    have t := (rankFromDisjointPaths_aux_step H x (mate y)).mp e
    rw [walkDigraph_aux_mate] at t
    have v : H.vertex x ∈ rankFromDisjointPaths_aux_sites H S := by
      rcases Int.units_eq_one_or (H.sign x) with a|a
      · exact ⟨x,hx,y,hy,⟨t,a⟩,rfl⟩
      exact ⟨y,hy,x,hx,⟨⟨t.2.1,t.1,t.2.2.1.symm,by rw [t.2.2.2,neg_neg]⟩,
        by rw [← neg_inj,← t.2.2.2,a]⟩,t.2.2.1.symm⟩
    rw [endc x t.1 v,endc y t.2.1 (t.2.2.1 ▸ v),t.2.2.1,t.2.2.2,neg_mul,neg_neg]
  rw [flip']
  rcases Int.units_eq_one_or (c x) with hx|hx <;> rw [hx] <;> decide

private theorem rankFromDisjointPaths_aux_round (q : ℕ) (hq : H.PackingAtMost q)
    (S : Finset (Node E R))
    (cov : Covers (Edge (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H))) S) :
    ∃ D ⊆ S, D.card ≤ q ∧
      Pairs (Edge (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H))) (S \ D) := by
  let f := rankFromDisjointPaths_aux_dart H
  obtain ⟨B,h⟩ := oddRemnants _ (fun _ _ e ↦ (Equality.shows f).symmetric e) S cov
  obtain ⟨D,sub,le,pair⟩ := h.defects
  refine ⟨D,sub,le.trans ?_,?_⟩
  · by_contra! large
    let a : Fin (q + 1) ↪ B := (Fin.castLEEmb (show q + 1 ≤ Fintype.card B by simpa using large)).trans
      (Fintype.equivFin B).symm.toEmbedding
    choose C unb inc using fun i ↦ rankFromDisjointPaths_aux_neg H (a i).val
      (h.1 _ (a i).property).2
    refine hq ⟨C,unb,fun i j ne ↦ Set.disjoint_left.mpr fun v u w ↦ ?_⟩
    obtain ⟨x,hx,y,hy,t,rfl⟩ := inc i u
    obtain ⟨z,hz,b,hb,t',e⟩ := inc j w
    have turn : H.Turn x b := ⟨t.1.1,t'.1.2.1,e.symm.trans t'.1.2.2.1,
      t.2.trans (t'.2.symm.trans t'.1.2.2.2)⟩
    have edge := (rankFromDisjointPaths_aux_step H x (mate b)).mpr
      (by rwa [walkDigraph_aux_mate])
    exact (h.2.1 _ (a i).property _ (a j).property
      (fun same ↦ ne (a.injective (Subtype.ext same)))).2 x hx b hb (Or.inr edge)
  convert pair using 1
  congr 2
  exact Subsingleton.elim ..

end

section

open Finset
open private Equality.extend Equality.clean_insert from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence
open private Equality.restrict_le from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

private theorem rankFromDisjointPaths_aux_minor {U : Type} [Fintype U] (f : I → Dart U) (p : ℕ)
    (round : ∀ S, Covers (Edge (Shared.Flow.directed f)) S →
      ∃ D ⊆ S, D.card ≤ p ∧ Pairs (Edge (Shared.Flow.directed f)) (S \ D)) :
    ∀ A X Y, X ⊆ A → Y ⊆ A → PartialCover (Edge (Shared.Flow.directed f)) A X Y →
    ∃ (D : Finset (State U)) (B : Matrix (State U) (State U) ℂ),
      D.card ≤ p ∧ D ⊆ (A \ X) ∩ (A \ Y) ∧ Bᵀ = -B ∧
      (∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (Shared.Flow.directed f) i j) ∧
      Equality.CleanMinor B ((A \ X) \ D) ((A \ Y) \ D) := by
  intro A X Y sx sy cov
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    have dec : (fun a b : State U ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (State U)) := Subsingleton.elim _ _
    obtain ⟨σ,bij,edge⟩ := cov
    rw [dec] at edge
    rw [← coe_sdiff,← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have eq : A \ X = A \ Y := eq_of_subset_of_card_le (fun z hz ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun a ↦ (mem_sdiff.mp hz).2 (sub a)⟩)
        (card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x,hx,e⟩ := bij.surjOn m
            exact ⟨x,hx,e⟩)).ge
      rw [← eq] at bij ⊢
      obtain ⟨D,incl,size,pairs⟩ := round _ ⟨σ,bij,edge⟩
      obtain ⟨B,hB,clean⟩ := Equality.clean_pairs f _ pairs
      refine ⟨D,B,size,by simpa using incl,hB.1,?_,clean⟩
      intro i j nz
      obtain ⟨a,b,c⟩ := hB.2 i j nz
      exact ⟨sdiff_subset (sdiff_subset a),sdiff_subset (sdiff_subset b),c⟩
    obtain ⟨y,hy,out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m,out⟩
    obtain ⟨hv,miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have small := @PartialCover.remove (State U) (Edge (Shared.Flow.directed f)) A X Y y σ
    rw [dec] at small
    have smaller := small bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz),sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne,hv⟩) (erase_subset_erase _ sy)
    obtain ⟨D,B,size,incl,sk,allowed,clean⟩ := ih _ (erase_ssubset m) _ sx' sy' smaller
    have hB : Equality.Based f (A.erase y) B := ⟨sk,allowed⟩
    have more := Equality.extend hB m hv (edge _ dom)
    have yn : y ∉ D := fun e ↦ notMem_erase _ _ (sdiff_subset (mem_inter.mp (incl e)).1)
    have zn : σ y ∉ D := fun e ↦ (mem_sdiff.mp (mem_inter.mp (incl e)).2).2 (mem_insert_self ..)
    refine ⟨D,_,size,?_,more.1,more.2,Equality.clean_insert hB ?_ (mem_sdiff.mpr ⟨dom,yn⟩)
      (fun a ↦ (mem_sdiff.mp (sdiff_subset a)).2 hy)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,miss⟩,zn⟩)⟩
    · intro i hi
      specialize incl hi
      simp only [mem_inter,mem_sdiff,mem_erase,mem_insert] at incl ⊢
      tauto
    have r : ((A \ X) \ D).erase y = (A.erase y \ X) \ D := by
      ext; simp [and_assoc]
    have c : ((A \ Y) \ D).erase (σ y) = (A.erase y \ insert (σ y) (Y.erase y)) \ D := by
      ext i
      by_cases h : i = y
      · simp [h,hy]
      simp [h,and_assoc,and_left_comm]
    rwa [r,c]

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

private theorem rankFromDisjointPaths_aux_project (x z : Node E R)
    (L : List (WalkVertex V E R)) (last : (Sum.inl x :: L).getLast? = some (.inl z))
    (ch : (Sum.inl x :: L).IsChain H.Arc) :
    (x :: L.filterMap walkDigraph_aux_erase).getLast? = some z ∧
    (x :: L.filterMap walkDigraph_aux_erase).IsChain
      (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H)).Adj := by
  match L with
  | [] => exact ⟨congrArg some (Sum.inl.inj (Option.some.inj last)),by simp⟩
  | v :: L =>
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨hx,rfl⟩ := (walkDigraph_aux_out H _ _).mp ha
    cases L with
    | nil => simp at last
    | cons u T =>
      obtain ⟨hb,ht⟩ := List.isChain_cons_cons.mp hc
      cases u with
      | inr s => rcases hb with ⟨a,_,_,⟨h,_⟩ | ⟨_,h⟩⟩ <;> contradiction
      | inl y =>
        obtain ⟨hy,he⟩ := ((walkDigraph H).2.1 _ _).mp hb
        obtain ⟨ev,es⟩ := Prod.mk.inj (Sum.inr.inj he)
        obtain ⟨hl,chain⟩ := rankFromDisjointPaths_aux_project y z T
          (by simpa only [List.getLast?_cons_cons] using last) ht
        change (x :: y :: T.filterMap walkDigraph_aux_erase).getLast? = _ ∧
          (x :: y :: T.filterMap walkDigraph_aux_erase).IsChain _
        exact ⟨by simpa only [List.getLast?_cons_cons] using hl,List.isChain_cons_cons.mpr
          ⟨(rankFromDisjointPaths_aux_step H _ _).mpr ⟨hx,hy,ev,by rw [← es,neg_neg]⟩,chain⟩⟩
termination_by L.length

private theorem rankFromDisjointPaths_aux_joins (F' : Set R) (X : Set (Node E R)) (t : ℕ)
    (paths : H.DisjointPaths ((mate ∘ leaf) '' F') X t) :
    Joins (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H))
      (univ.image (fun i : F' ↦ mate (leaf i.val))) (univ.image (fun j : X ↦ j.val)) t := by
  obtain ⟨π,hπ,sep⟩ := paths
  let D := Shared.Flow.directed (rankFromDisjointPaths_aux_dart H)
  have one (i : Fin t) : ∃ P : DirPath D,
      (∃ f ∈ F', P.start = mate (leaf f)) ∧ P.finish ∈ X ∧
      ∀ x ∈ P.verts, x ∈ nodes (π i) := by
    obtain ⟨⟨_,ch⟩,nd,⟨_,⟨f,hf,rfl⟩,head⟩,y,hy,last⟩ := hπ i
    cases e : π i with
    | nil => simp [e] at head
    | cons u L =>
      rw [e] at ch nd head last
      have a : u = .inl (mate (leaf f)) := Option.some.inj head
      subst u
      obtain ⟨hl,c⟩ := rankFromDisjointPaths_aux_project H _ y L last ch
      have nd' := List.Nodup.filterMap (f := walkDigraph_aux_erase) (by
        rintro (x | x) (y | y) b ha hb <;> simp [walkDigraph_aux_erase] at ha hb
        exact congrArg Sum.inl (ha.trans hb.symm)) nd
      refine ⟨⟨⟨_,List.cons_ne_nil _ _,c⟩,nd'⟩,⟨f,hf,rfl⟩,?_,?_⟩
      · rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hl
        exact Eq.mpr (congrArg (· ∈ X) (Option.some.inj hl)) hy
      intro b hb
      change b ∈ (Sum.inl (mate (leaf f)) :: L).filterMap walkDigraph_aux_erase at hb
      obtain ⟨w,m,h⟩ := List.mem_filterMap.mp hb
      cases w with
      | inr _ => contradiction
      | inl x => exact (Option.some.inj h : x = b) ▸ m
  choose P ps pt incl using one
  let A : Linkage D t := ⟨P,fun i j ne x hx hy ↦
    Set.disjoint_left.mp (sep ne) (incl i x hx) (incl j x hy)⟩
  have dec : (fun a b : Node E R ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Node E R)) := Subsingleton.elim _ _
  refine ⟨A,?_,?_⟩
  · rw [dec]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,e⟩ := ps i
    exact mem_image.mpr ⟨⟨f,hf⟩,mem_univ _,e.symm⟩
  rw [dec]
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨⟨_,pt i⟩,mem_univ _,rfl⟩

omit [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G] in
private theorem rankFromDisjointPaths_aux_edge (x y : Node E R)
    (e : Edge (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H)) x y) :
    H.IsLink x y ∨ H.IsLink y x := by
  rcases e with rfl|e
  · cases h : x.2
    · exact Or.inl (Or.inl ⟨h,rfl⟩)
    exact Or.inr (Or.inl ⟨by simp [Shared.Flow.mate,h],(walkDigraph_aux_mate x).symm⟩)
  have t := (rankFromDisjointPaths_aux_step H x (mate y)).mp e
  rw [walkDigraph_aux_mate] at t
  rcases Int.units_eq_one_or (H.sign x) with hx|hx
  · exact Or.inl (Or.inr ⟨t,hx⟩)
  exact Or.inr (Or.inr ⟨⟨t.2.1,t.1,t.2.2.1.symm,by rw [t.2.2.2,neg_neg]⟩,
    by rw [← neg_inj,← t.2.2.2,hx]⟩)

private theorem rankFromDisjointPaths_aux_poly {S T : Finset J}
    (P : Matrix J J (MvPolynomial I ℂ)) (a : I → ℂ)
    (sz : S.card = T.card) (clean : Equality.CleanMinor (P.map (MvPolynomial.eval a)) S T) :
    Equality.CleanMinor (P.map (algebraMap _ (Functions I ℂ))) S T := by
  let e : T ≃ S := Fintype.equivOfCardEq (by simpa using sz.symm)
  rw [Equality.clean_det _ e] at clean ⊢
  let A := P.submatrix (fun x ↦ (e x).val) ((↑) : T → J)
  intro zero
  replace zero := ((algebraMap (MvPolynomial I ℂ) (Functions I ℂ)).map_det A).trans zero
  have hp := (IsFractionRing.injective (MvPolynomial I ℂ) (Functions I ℂ)).eq_iff.mp
    (zero.trans (map_zero _).symm)
  exact clean (((MvPolynomial.eval a).map_det A).symm.trans (by rw [hp,map_zero]))

omit [Fintype V] [Fintype E] [Fintype R] [Fintype G] in
private theorem rankFromDisjointPaths_aux_lift {S T : Finset (Node E R)}
    (B : Matrix (Node E R) (Node E R) ℂ)
    (sk : Bᵀ = -B) (supp : ∀ x y, B x y ≠ 0 →
      Edge (Shared.Flow.directed (rankFromDisjointPaths_aux_dart H)) x y)
    (sz : S.card = T.card) (clean : Equality.CleanMinor B S T) :
    Equality.CleanMinor (H.T 1) S T := by
  let P : Matrix (Node E R) (Node E R) (MvPolynomial H.Link ℂ) :=
    Matrix.of fun x y ↦ if h : H.IsLink x y then MvPolynomial.X ⟨(x,y),h⟩
      else if h : H.IsLink y x then -MvPolynomial.X ⟨(y,x),h⟩ else 0
  let a : H.Link → ℂ := fun e ↦ B e.val.1 e.val.2
  have e₁ : P.map (MvPolynomial.eval a) = B := by
    ext x y
    by_cases h : H.IsLink x y
    · simp [P,a,h]
    by_cases g : H.IsLink y x
    · have eq : B y x = -B x y := congrArg (fun M ↦ M x y) sk
      simp [P,a,h,g,eq]
    have zero : B x y = 0 := by
      by_contra bad
      exact (rankFromDisjointPaths_aux_edge H _ _ (supp _ _ bad)).elim h g
    simp [P,h,g,zero]
  have e₂ : P.map (algebraMap _ H.𝔽) = H.T 1 := by
    ext x y
    by_cases h : H.IsLink x y <;> by_cases g : H.IsLink y x <;>
      simp [P,PortGraph.T,h,g,z]
  rw [← e₁] at clean
  rw [← e₂]
  exact rankFromDisjointPaths_aux_poly P a sz clean

end

section

open Finset
open private Equality.restrict_le from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

/-- Lemma I.11 (Rank from disjoint paths). At packing number at most q,
t paths disjoint on object nodes from mates of F' to X give rank at least t − q. -/
theorem rankFromDisjointPaths [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q)
    (F' : Set R) (X : Set (Node E R)) (t : ℕ)
    (paths : H.DisjointPaths ((mate ∘ leaf) '' F') X t) :
    t - q ≤ ((H.T 1)⁻¹.submatrix (fun f : F' ↦ leaf f.val) (fun x : X ↦ x.val)).rank := by
  obtain ⟨S,Y,right,left,sx,sy,cov⟩ :=
    LooseCover.rectangular (rankFromDisjointPaths_aux_joins H F' X t paths)
  have dec : (fun a b : Object E R ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Object E R)) := Subsingleton.elim _ _
  have minor := rankFromDisjointPaths_aux_minor (rankFromDisjointPaths_aux_dart H) q
  rw [dec] at minor left
  obtain ⟨D,B,size,sub,sk,allowed,clean⟩ := minor (rankFromDisjointPaths_aux_round H q hq) _ S Y
    (subset_univ _) (subset_univ _) cov
  have lifted := rankFromDisjointPaths_aux_lift H B sk (fun x y e ↦ (allowed x y e).2.2) (by
    rw [card_sdiff_of_subset (sub.trans inter_subset_left),
        card_sdiff_of_subset (sub.trans inter_subset_right),
        card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),sx,sy]) clean
  rw [image_image] at left
  rw [← sx,Nat.sub_le_iff_le_add]
  exact (Equality.nullity _ (characterSumsOfPfaffians_aux_inverse H 1).1 S Y D lifted).trans
    (Nat.add_le_add (Equality.restrict_le _ (fun f : F' ↦ leaf f.val)
      (fun x : X ↦ x.val) S Y right left) size)

end
end GroupOptimization.DeltaModularIP.Cut
end
