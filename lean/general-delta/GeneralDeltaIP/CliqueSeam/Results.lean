import GeneralDeltaIP.CliqueSeam.Free
import GeneralDeltaIP.Binary.Metric

/-! # Bounding the cost of changing the interior relation -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Module Binary Relations
open scoped Classical

namespace Stitch

variable {E T V : Type} [Fintype E]

abbrev Triple (E T V : Type) := Bits (E ⊕ T) × Bits E × Bits V

def output (E T V : Type) : Triple E T V →ₗ[ZMod 2] Bits E :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)

private theorem zero (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V) :
    Fits I X a c 0 0 0 := by
  refine ⟨fun _ _ ↦ rfl,fun y _ ↦ ?_⟩
  have empty (j : T ⊕ V) : Sum.elim (marks E T 0) (0 : Bits V) j = 0 := by
    cases j <;> rfl
  rw [empty,empty,dotProduct_zero,add_zero]

/-- The fitting conditions form a fixed subspace, independent of which
interior relation is imposed on the first coordinate. -/
def constraints (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V) :
    Submodule (ZMod 2) (Triple E T V) where
  carrier := {u | Fits I X a c u.2.1 u.1 u.2.2}
  zero_mem' := zero I X a c
  add_mem' := by
    rintro ⟨z,x,v⟩ ⟨w,y,u⟩ ⟨eq,check⟩ ⟨eq',check'⟩
    change Fits I X a c (x+y) (z+w) (v+u)
    refine ⟨fun i hi ↦ congrArg₂ (· + ·) (eq hi) (eq' hi),?_⟩
    have add (j : T ⊕ V) : Sum.elim (marks E T (z+w)) (v+u) j =
        Sum.elim (marks E T z) v j + Sum.elim (marks E T w) u j := by
      cases j <;> rfl
    intro r hr
    rw [dotProduct_add,check r hr,check' r hr,add,add,add_add_add_comm]
  smul_mem' := by
    intro b u hu
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl|rfl
    · rw [zero_smul]
      exact zero I X a c
    rw [one_smul]
    exact hu

theorem projected (W : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B : Relations.Rel E T) (rows : ∀ x, x ∈ W ↔ Stitched I X a c B x) :
    W = ((B.prod ⊤) ⊓ constraints I X a c).map (output E T V) := by
  ext x
  rw [rows]
  constructor
  · rintro ⟨z,hz,v,fit⟩
    exact ⟨(z,x,v),⟨⟨hz,trivial⟩,fit⟩,rfl⟩
  rintro ⟨⟨z,y,v⟩,⟨⟨hz,_⟩,fit⟩,rfl⟩
  exact ⟨z,hz,v,fit⟩

end Stitch

theorem seamCost : SeamCost := by
  intro E T V _ _ _ b U W I X a c B H seam le cost rows
  constructor
  · intro x hx
    obtain ⟨z,hz,v,fit⟩ := (rows x).mp hx
    exact (seam.rows x).mpr ⟨z,le hz,v,fit⟩
  rw [Stitch.projected U I X a c B seam.rows,Stitch.projected W I X a c H rows]
  refine (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans ?_)
  rw [distance_prod_right,distance_comm,distance_of_le le]
  omega

end GroupOptimization.GeneralDeltaIP.Clique
