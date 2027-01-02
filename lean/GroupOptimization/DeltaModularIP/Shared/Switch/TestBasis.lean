import GroupOptimization.DeltaModularIP.Shared.Switch.Templates
import GroupOptimization.DeltaModularIP.Shared.TableRegion.TableParts

/-! # Using a geometric dichotomy to bound separated bases and localize the display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

open PotentialTable TableEdit TableCut TableRegion

def Apart (own : V → W) (near : W → W → Prop) (S : Set V) :=
  ∀ u ∈ S, ∀ v ∈ S, near (own u) (own v) → u = v

def Ready (a z : E → V) (own : V → W) (ok deep : Set W) (near : W → W → Prop)
    (h n s k : ℕ) :=
  ∀ X Y : Set V, X ⊆ own ⁻¹' (ok ∩ neighborhood near deep) → Y ⊆ own ⁻¹' ok →
    Disjoint X Y → Apart own near (X ∪ Y) → X.ncard = Y.ncard → k < Y.ncard →
      Flexible a z X Y h n s

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Bounding a common basis on separated lists of marks -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open TableRegion

private theorem as_marks {F V : Type} {A : Set (F ⊕ V)} {S : Set V}
    (sub : A ⊆ Sum.inr '' S) : ∃ X ⊆ S, A = Sum.inr '' X := by
  refine ⟨Sum.inr ⁻¹' A,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,eq⟩ := sub hv
    exact Sum.inr.inj eq ▸ hu
  ext e
  constructor
  · intro he
    obtain ⟨v,_,rfl⟩ := sub he
    exact ⟨v,he,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact hv

theorem basisTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    open BoxGrid Subdivision in
    open PotentialTable TableEdit TableCut in
    ∀ m h n s, Obstruction m h n s →
      ∀ {F V W E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
        (T : Relations.Rel F V) (own : V → W) (ok deep : Set W) (near : W → W → Prop) (k : ℕ),
        Faithful T → EvenMarks T → ¬ HasMinor (display a z T) (Clique.gradient m) →
        Ready a z own ok deep near h n s k → Test T own ok deep near k := by
  rintro m h n s obstruction F V W E _ _ _ a z T own ok deep near k
    faithful even excluded ready A B H d ⟨left,right,sep,far⟩ sizeA sizeB basis
  obtain ⟨X,hx,rfl⟩ := as_marks left
  obtain ⟨Y,hy,rfl⟩ := as_marks right
  rw [Set.ncard_image_of_injective _ Sum.inr_injective] at sizeA sizeB
  have dis : Disjoint X Y :=
    Set.disjoint_left.mpr fun v vx vy ↦ Set.disjoint_left.mp sep
      (Set.mem_image_of_mem Sum.inr vx) (Set.mem_image_of_mem Sum.inr vy)
  have apart : Apart own near (X ∪ Y) := by
    rw [← Set.image_union] at far
    exact fun u hu v hv ↦ far u v (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hv)
  subst d
  by_contra! large
  exact obstruction a z T X Y H faithful even excluded dis (by rwa [sizeB])
    (ready X Y hx hy dis apart sizeB.symm (by rwa [sizeB]))

end GroupOptimization.DeltaModularIP.Shared.Switch
