import GroupOptimization.DeltaModularIP.Shared.Cylinder.Layer
import GroupOptimization.DeltaModularIP.Shared.ReturnTest.ReturnCut
import GroupOptimization.DeltaModularIP.Shared.Device.Extract
import GroupOptimization.DeltaModularIP.Shared.Device.Steps

/-! # Replaying observations on the retained physical labels -/

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Relations Block PairRepair Exterior Transport Strip Function

private theorem replay {E F M J : Type} (T : Relations.Rel E M) (D A B P : Set E)
    (u : F → E) (j : J → F) (keep : kept A B P u) :
    observe T (finalPins D A B P)ᶜ (u ∘ j) =
      observe (actual T A P u) (u ⁻¹' (finalPins D A B P)ᶜ) j := by
  rw [observe,observe,Set.preimage_compl,compl_compl,compl_compl]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    have early : x ∈ center T (Sum.inl '' (A ∩ P)) := by
      refine mem_cut.mpr ⟨mem,?_⟩
      rintro _ ⟨e,he,rfl⟩
      exact pin _ ⟨e,Or.inr he.2,rfl⟩
    refine ⟨_,mem_cut.mpr ⟨⟨x,early,rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨e,he,rfl⟩
      exact pin _ ⟨u e,he,rfl⟩
    funext a
    cases a <;> rfl
  rintro ⟨y,hy,rfl⟩
  obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_cut.mp hy
  obtain ⟨mem,early⟩ := mem_cut.mp hx
  refine ⟨x,mem_cut.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    by_cases hit : e ∈ Set.range u
    · obtain ⟨i,rfl⟩ := hit
      exact pin _ ⟨i,he,rfl⟩
    rcases keep.2 hit with old | omitted
    · exact early _ ⟨e,old,rfl⟩
    rcases he with h | h
    · exact (h.2 (Or.inr omitted.1)).elim
    · exact (omitted.2 h).elim
  funext a
  cases a <;> rfl

theorem reindex :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Linkage Cylinder in
    ∀ {E F M N J : Type} (T : Relations.Rel E M) (v : M → N)
      (D A B P : Set E) (q : J → E) (u : F → E), Injective q →
      Disjoint (Set.range q) (A ∪ B) → kept A B P u →
      ∃ j : J → F, Injective j ∧ u ∘ j = q ∧
        observe (restrictTo v T) (finalPins D A B P)ᶜ q =
          observe (restrictTo v (actual T A P u)) (u ⁻¹' (finalPins D A B P)ᶜ) j := by
  intro E F M N J T v D A B P q u inj dis keep
  have hit (i : J) : q i ∈ Set.range u := by
    by_contra out
    apply Set.disjoint_left.mp dis (Set.mem_range_self i)
    rcases keep.2 out with left | right
    · exact Or.inl left.1
    · exact Or.inr right.1
  choose j eq using hit
  have comp : u ∘ j = q := funext eq
  have one : Injective j := fun i l same ↦ inj
    ((eq i).symm.trans ((congrArg u same).trans (eq l)))
  refine ⟨j,one,comp,?_⟩
  rw [← comp,commute,commute,replay T D A B P u j keep]

theorem vertex :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Linkage Cylinder in
    ∀ {E F M N J : Type} [Fintype E] [Fintype M] [Fintype F] [Fintype N] [Fintype J]
      (T : Relations.Rel E M) (v : M → N) (D A B P : Set E) (q : J → E)
      (u : F → E) (e : ℕ), Injective q →
      Disjoint (Set.range q) (A ∪ B) → kept A B P u →
      repair (dual (actual T A P u)) e →
      repair (dual (observe (restrictTo v T) (finalPins D A B P)ᶜ q)) e := by
  intro E F M N J _ _ _ _ _ T v D A B P q u e inj dis keep small
  obtain ⟨j,one,_,eq⟩ := reindex T v D A B P q u inj dis keep
  rw [eq]
  exact observeVertex _ _ j e one (restrictVertex v _ e small)

theorem both :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Linkage Cylinder in
    ∀ {E F J : Type} [Fintype E] [Fintype F] [Fintype J] {m n : ℕ}
      (T : Relations.Rel E (Fin (n+1))) (i : Fin (m+1) ↪o Fin (n+1))
      (v : Fin (n+1) → Fin (m+1)) (D A B P : Set E) (q : J → E)
      (u : F → E) (e : ℕ), groups i v → Injective q →
      Disjoint (Set.range q) (A ∪ B) → kept A B P u →
      within (actual T A P u) e →
      within (observe (restrictTo v T) (finalPins D A B P)ᶜ q) e := by
  intro E F J _ _ _ m n T i v D A B P q u e spec inj dis keep small
  obtain ⟨j,one,_,eq⟩ := reindex T v D A B P q u inj dis keep
  rw [eq]
  exact observeBoth _ _ j e one (restrictBoth i v _ e spec small)

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

/-! # Uniform repair bounds and their return to the original test -/

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Relations PairRepair Exterior Transport Cylinder

private theorem raise {E M : Type} [Fintype E] [Fintype M] {T : Relations.Rel E M}
    {r e : ℕ} (h : repair T r) (le : r ≤ e) : repair T e := by
  obtain ⟨R,even,gen,cost⟩ := h
  exact ⟨R,even,gen,cost.trans le⟩

theorem uniform :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Strip Linkage in
    ∀ k, ∃ e m, 2 ≤ m ∧ Prices k e m := by
  intro k
  obtain ⟨a,fan⟩ := spoked k
  obtain ⟨b,m,hm,ring⟩ := disk k
  refine ⟨max 1 (max a b),m,hm,?_,?_⟩
  · intro E M _ _ U h
    rcases h with small | ⟨I,V,inst,l,r,u,inv,free,test,link⟩
    · exact raise (LinkedTest.short U) (small.trans (le_max_left _ _))
    · exact raise (fan U l r u inv free test link) (by omega)
  · rintro E _ d U ⟨inv,free,I,V,inst,l,r,u,test,link⟩
    exact (ring U l r u inv free test link).imp
      (fun h ↦ raise h (by omega)) (fun h ↦ raise h (by omega))

theorem returnFan :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Strip Linkage in
    ∀ {E M N J : Type} [Fintype E] [Fintype M] [Fintype N] [Fintype J] {k e m : ℕ},
      Prices k e m → ∀ (T : Relations.Rel E M) (v : M → N)
      (D A B P : Set E) (q : J → E), Injective q → Disjoint (Set.range q) (A ∪ B) →
      fanCut T A B P k → repair (dual (observe (restrictTo v T) (finalPins D A B P)ᶜ q)) e := by
  rintro E M N J _ _ _ _ k e m price T v D A B P q inj dis
    ⟨F,G,H,I,_,_,_,_,U,a,b,p,u,keep,eq,fan⟩
  apply vertex T v D A B P q u e inj dis keep
  rw [eq]
  exact edgeTransfer U a b p e (price.fan U fan)

theorem returnDisk :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Strip Linkage in
    ∀ {E J : Type} [Fintype E] [Fintype J] {k e m n l : ℕ}, Prices k e m →
      ∀ (T : Relations.Rel E (Fin (n+1))) (i : Fin (l+1) ↪o Fin (n+1))
      (v : Fin (n+1) → Fin (l+1)) (D A B P : Set E) (q : J → E),
      groups i v → Injective q → Disjoint (Set.range q) (A ∪ B) →
      ringCut T A B P k m → within (observe (restrictTo v T) (finalPins D A B P)ᶜ q) e := by
  intro E J _ _ k e m n l price T i v D A B P q spec inj dis cut
  rcases cut with fan | ⟨F,G,I,_,_,_,d,U,a,b,p,u,keep,eq,ann,cyl⟩
  · exact Or.inl (returnFan price T v D A B P q inj dis fan)
  apply both T i v D A B P q u e spec inj dis keep
  rw [eq]
  obtain ⟨onVertices,onGaps⟩ := annularTransfer U a b p e cyl.1 ann
  exact (price.disk U cyl).imp onVertices onGaps

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

/-! # Uniform experiment prices after one compression -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.DeltaModularIP.Shared.Flag Device

theorem pricesOf {e : ℕ} (price : Prices k e m) (le : h ≤ k) : Prices h e m := by
  constructor
  · intro E M _ _ U cut
    apply price.fan
    rcases cut with small | ⟨I,V,inst,a,b,p,inv,free,⟨L,out,cost⟩,fan⟩
    · exact Or.inl small
    · exact Or.inr ⟨I,V,inst,a,b,p,inv,free,⟨L,out,cost.trans le⟩,fan⟩
  · rintro E _ n U ⟨inv,free,I,V,inst,a,b,p,⟨L,out,cost⟩,disk⟩
    exact price.disk U ⟨inv,free,I,V,inst,a,b,p,⟨L,out,cost.trans le⟩,disk⟩

theorem compressionCost [Fintype E] [Fintype I] {W : Space E} {Z : Space I}
    (step : Compression W Z) : nonregularity Z ≤ nonregularity W := by
  obtain ⟨C,inst,t,s,Y,f,frame,give,rfl⟩ := Device.normalize W Z step
  exact Device.compressionFlags t s Y f frame W give

theorem locateOf (checked : (
    open Compass WallGraph in
    ∀ s : ℕ, ∃ w : ℕ, ∀ {E I : Type} [Fintype E] {n k m e : ℕ},
      Prices k e m → ∀ (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
      (T : Relations.Rel E (Fin (n+1))), works a b p S T k m s w → experiments a b p S T s e)) :
    open Compass WallGraph in
    Place → FindSite := by
  intro place k
  obtain ⟨e,m,two,price⟩ := uniform k
  refine ⟨e,?_⟩
  intro s h large
  obtain ⟨w,test⟩ := checked s
  obtain ⟨r,find⟩ := place m s w h two large
  refine ⟨r,?_⟩
  intro E _ W flags display
  obtain ⟨I,fin,Z,S,compress,left,right,J,verts,n,a,b,p,T,supp,shift,free,eq,working⟩ :=
    find W display
  have localPrice := pricesOf price ((compressionCost compress).trans flags)
  exact ⟨I,fin,Z,S,compress,left,right,J,verts,n,a,b,p,T,supp,shift,free,eq,
    test localPrice a b p S T working⟩

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

end
