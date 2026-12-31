import GeneralDeltaChallenges.MosaicTangle
import GeneralDeltaIP.GridDual.Results

/-! # The ranks on the two shores of a cut in a cone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem rank_pull {S : Set E} (U : Space E) (f : I → E) (hits : ∀ i, f i ∈ S)
    [Fintype E] : finrank (ZMod 2) (Replication.copies U f) ≤ finrank (ZMod 2) (project U S) := by
  let g : I → S := fun i ↦ ⟨f i,hits i⟩
  have eq : Replication.copies U f = (project U S).map (Replication.read (ZMod 2) g) := by
    rw [project,← Submodule.map_comp]
    rfl
  rw [eq]
  exact Submodule.finrank_map_le ..

theorem spoke_rank (S : Set (Cone n)) :
    (Sum.inr ⁻¹' S).ncard ≤ finrank (ZMod 2) (project (cone n) S) := by
  let T : Set (Vertex n) := Sum.inr ⁻¹' S
  let f : T → Cone n := fun i ↦ .inr i.val
  have eq : Replication.copies (cone n) f = ⊤ := by
    apply top_unique
    intro x _
    let y : Bits (Vertex n) := fun i ↦ if h : i ∈ T then x ⟨i,h⟩ else 0
    refine ⟨rays n y,⟨y,rfl⟩,?_⟩
    funext i
    change y i.val = x i
    simp [y,i.property]
  have bound := rank_pull (S := S) (cone n) f (fun i ↦ i.property)
  rw [eq,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  exact bound

theorem ordinary_rank (S : Set (Cone n)) :
    finrank (ZMod 2) (project (gradient n) (Sum.inl ⁻¹' S)) ≤
      finrank (ZMod 2) (project (cone n) S) := by
  let f : ↥(Sum.inl ⁻¹' S) → Cone n := fun i ↦ .inl i.val
  have eq : Replication.copies (cone n) f = project (gradient n) (Sum.inl ⁻¹' S) := by
    rw [Replication.copies,project,cone,Grid.gradient,← LinearMap.range_comp,← LinearMap.range_comp]
    rfl
  rw [← eq]
  exact rank_pull _ _ (fun i ↦ i.property)

end GroupOptimization.GeneralDeltaIP.Mosaic
