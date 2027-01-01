import GeneralDeltaIP.Paper3.KpExterior
import GeneralDeltaIP.PortNear.Results

/-! # Distance under changes of the domain and both readings of a join -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Pair.Presentation Terminal

theorem kernel_change (L R : Bits E →ₗ[ZMod 2] Bits M)
    (W : Space M) (bound : ∀ x ∈ X, L x - R x ∈ W) :
    distance (X ⊓ LinearMap.ker L) (X ⊓ LinearMap.ker R) ≤ finrank (ZMod 2) W := by
  have one (p q : Bits E →ₗ[ZMod 2] Bits M) (cover : ∀ x ∈ X, p x - q x ∈ W) :
      finrank (ZMod 2) ↥(X ⊓ LinearMap.ker p) ≤
        finrank (ZMod 2) ↥((X ⊓ LinearMap.ker p) ⊓ (X ⊓ LinearMap.ker q)) + finrank (ZMod 2) W := by
    have sub : (X ⊓ LinearMap.ker p).map q ≤ W := by
      rintro _ ⟨x,hx,rfl⟩
      simpa [LinearMap.mem_ker.mp hx.2] using W.neg_mem (cover x hx.1)
    have d := finrank_map_add_finrank_inf_ker (X ⊓ LinearMap.ker p) q
    have le := Submodule.finrank_mono sub
    rw [← inf_assoc,inf_eq_left.mpr (show X ⊓ LinearMap.ker p ≤ X from inf_le_left)]
    omega
  apply (distance_le_iff ..).mpr
  exact ⟨one L R bound,by
    rw [inf_comm (X ⊓ LinearMap.ker L)]
    exact one R L (fun x hx ↦ by simpa only [neg_sub] using W.neg_mem (bound x hx))⟩

theorem join_cost (A D : Space E)
    (side : Pair.Supported A I) (ext : Pair.Supported X Iᶜ)
    (f f' g g' : Bits E →ₗ[ZMod 2] Bits M) :
    distance ((A ⊔ X) ⊓ LinearMap.ker (combine I f g))
        ((D ⊔ X) ⊓ LinearMap.ker (combine I f' g')) ≤
      finrank (ZMod 2) (A.map (f-f')) + finrank (ZMod 2) (X.map (g-g')) + distance A D := by
  let Y := A.map (f-f')
  let Z := X.map (g-g')
  let W := (Y ⊔ Z).map (terminal _ (Fin 4))
  have rank : finrank (ZMod 2) W ≤ finrank (ZMod 2) Y + finrank (ZMod 2) Z :=
    (Submodule.finrank_map_le _ _).trans ((Nat.le_add_right _ _).trans
      (Submodule.finrank_sup_add_finrank_inf_eq Y Z).le)
  refine (distance_triangle _ ((A ⊔ X) ⊓ LinearMap.ker (combine I f' g')) _).trans
    (Nat.add_le_add ((kernel_change _ _ W ?_).trans rank)
      ((distance_inf_le ..).trans (distance_sup_le A D X)))
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [Pair.Presentation.read (side x hx) (ext y hy),
    Pair.Presentation.read (side x hx) (ext y hy),← map_sub,add_sub_add_comm]
  exact ⟨_,Submodule.mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
