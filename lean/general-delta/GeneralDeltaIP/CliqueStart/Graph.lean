import GeneralDeltaChallenges.CliqueSpanning
import GeneralDeltaIP.TestPivot.Basic
import GeneralDeltaIP.Binary.Duality

/-! # From independent classes of vertex potentials to a graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

variable [Fintype E] [Fintype M]

theorem only_marks (B : Relations.Rel E M) :
    dual (B.map (marks E M)) = attainable (dual B) Set.univ := by
  have dot (x : Bits (E ⊕ M)) (z : Bits M) :
      x ⬝ᵥ Sum.elim (0 : Bits E) z = marks E M x ⬝ᵥ z := by
    simp [dotProduct,Fintype.sum_sum_type]
    rfl
  ext z
  constructor
  · intro hz
    refine ⟨Sum.elim (0 : Bits E) z,mem_pinned.mpr ⟨mem_dual.mpr ?_,fun _ _ ↦ rfl⟩,rfl⟩
    exact fun x hx ↦ (dot x z).trans (mem_dual.mp hz _ ⟨x,hx,rfl⟩)
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hd,h0⟩ := mem_pinned.mp hx
  have eq : Sum.elim (0 : Bits E) (marks E M x) = x := by
    funext i
    rcases i with i|m
    · exact (h0 i (Set.mem_univ i)).symm
    rfl
  apply mem_dual.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [← dot,eq]
  exact mem_dual.mp hd _ hy

end GroupOptimization.GeneralDeltaIP.Clique
