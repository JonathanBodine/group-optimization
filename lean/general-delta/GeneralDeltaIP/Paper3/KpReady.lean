import GeneralDeltaIP.Paper3.KpTransfer

/-! # Folding a clean submodel onto a robust ordinary graph -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed
variable {m n b d s : ℕ} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I₀ P : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

variable {Q : Set E} {l : ℕ} {q₀ : Edge n → E} {π : M → M} {r₁ : Fin n → M}
    {A W : Space E} {tag : E → E} {B₀ : Set (M ⊕ E)}

structure Ready (U X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) (P : Set E) (q : Edge n → E) (p : M → M) (r : Fin n → M)
    (L : Fin n → Set (M ⊕ E)) : Prop extends Folded U X t f g R Y P q p r L where
  robust : Robust (stars (sees X t f R)) (body (sees X t f R) R)
  kept : ∀ i, L i ⊆ body (sees X t f R) R

theorem trimmed {L : Fin n → Set (M ⊕ E)}
    (model : Folded U X t f g R Y P q₀ π r₁ L)
    (rob : Robust (stars (sees X t f R)) (body (sees X t f R) R)) :
    ∃ L', Ready U X t f g R Y P q₀ π r₁ L' := by
  let T := sees X t f R
  let D : Set (M ⊕ E) := retained Rᶜ
  have sub (i) : L i ⊆ D := by
    rintro _ h ⟨v,out,rfl⟩
    exact out ((model.ordinary _ _).mp h).1
  have closed : Closed (stars T) D (body T R) := by
    intro x hx y hy b S path inc
    rintro (v|i) hv
    · exact (show v ∈ R from not_not.mp fun h ↦ inc hv ⟨v,h,rfl⟩)
    by_cases left : Sum.inr i = x
    · exact left.symm ▸ hx
    by_cases right : Sum.inr i = y
    · exact right.symm ▸ hy
    exact (Interior.many (Interior.internal path inc hv left right)).mono Set.inter_subset_left
  have full := closedModel (stars T) L D _ model.full closed sub
    (fun i ↦ ⟨_,(model.ordinary i _).mpr ⟨model.reps i,rfl⟩,model.reps i⟩)
  refine ⟨_,⟨⟨model.duality,model.visible,model.labels,model.away,model.reps,full,?_⟩,
    rob,fun _ ↦ Set.inter_subset_right⟩⟩
  intro i x
  exact ⟨fun h ↦ (model.ordinary _ _).mp h.1,
    fun h ↦ ⟨(model.ordinary _ _).mpr h,h.1⟩⟩

theorem core_region (disp : SplitDisplay U Q l tag A W f g)
    (region : Region A P tag f q₀ π r₁ Y B₀) (hn : 5 ≤ n) :
    ∃ B ⊆ B₀, ∃ r : Fin n → M, Region A P tag f q₀ π r Y B ∧
      Robust (stars (boundary A tag f)) B := by
  obtain ⟨L,full,sub,align⟩ := region.model
  obtain ⟨B,hB,cl,model,rob⟩ := robust_core (by omega) full sub
  have closed : Closed (stars (boundary A tag f)) (retained Y) B := by
    intro x hx y hy b S path keep
    exact cl _ hx _ hy b S path (region.closed _ (hB hx) _ (hB hy) b S path keep)
  obtain ⟨r,reg⟩ := region_of_model region.classes disp.boundary_small hn
    (hB.trans region.inside) closed region.away model (fun _ ↦ Set.inter_subset_right)
    (fun i x ↦ ⟨fun h ↦ ⟨h.2,((align _ _).mp h.1).2⟩,fun h ↦
      ⟨(align _ _).mpr ⟨hB h.1,h.2⟩,h.1⟩⟩)
  exact ⟨B,hB,r,reg,rob⟩

theorem ready (disp : SplitDisplay U Q l tag A W f g)
    (region₀ : Region A P tag f q₀ π r₁ Y B₀) (hn : 5 ≤ n)
    (clear₀ : Cleared A tag f g (publicPart B₀))
    (through₀ : NoThroughGain A tag f g (publicPart B₀) Y) :
    ∃ X t R r L, Ready U X t f g R Y P q₀ π r L := by
  obtain ⟨B,part,r,region,rob⟩ := core_region disp region₀ hn
  have small : publicPart B ⊆ publicPart B₀ := Set.preimage_mono part
  have clear := clear₀.mono small
  have through := stableThrough A tag f g (publicPart B₀) Y (publicPart B) Y
    disp.boundary_small clear₀ small Set.Subset.rfl
    (fun i u hu v hv ↦ through₀ i u (small hu) v (small hv))
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let X := fold A f O
  let T := boundary A tag f
  let h := g
  obtain ⟨t,pieces⟩ : ∃ t, Pieces X t := splitComponents X
  have focus := foldFocus A tag t f Y B disp.cells.1 pieces region.inside region.closed
  have dis : Disjoint R Y :=
    Set.disjoint_left.mpr fun x hx hy ↦ region.inside hx ⟨x,hy,rfl⟩
  have vis := visibleComponents U A W _ tag t f h R Y disp dis clear through pieces focus
  have off : Disjoint R O := Set.disjoint_left.mpr fun _ hx out ↦ out (.inl hx)
  have rep := oldCenters U A W _ tag t f h R O disp off pieces focus
  obtain ⟨L,full,sub,align⟩ := region.model
  let K := fun i ↦ L i ∩ trimPart T B
  have roots (i) : Sum.inl (r i) ∈ L i := (align _ _).mpr ⟨region.reps i,rfl⟩
  have inner := innerModel T Y B L region.inside region.closed full sub
    (fun i ↦ ⟨_,roots i⟩)
  obtain ⟨J,model,ordinary⟩ := transferBranches _ _ K rep inner
    (fun i ↦ ⟨r i,roots i,region.reps i,trivial⟩)
  have duality : dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker h := by
    rw [show X = fold A f O from rfl,FoldList.kernels,← disp.visible]
    exact disp.extra
  have labels := foldWitness A P tag f _ π r O region.classes
    (fun i ↦ Set.disjoint_left.mp off (region.reps i))
  refine ⟨X,t,R,r,?_⟩
  refine trimmed (L := J) ⟨duality,vis,labels,region.away,region.reps,model,?_⟩
    (robust_image B rob rep (fun _ ↦ Set.inter_subset_right))
  intro i x
  rw [ordinary]
  exact ⟨fun hit ↦ (align i x).mp hit.1,fun pair ↦ ⟨(align i x).mpr pair,pair.1,trivial⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
