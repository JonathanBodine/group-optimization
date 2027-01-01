import GeneralDeltaChallenges.AstraDiskCompass
import GeneralDeltaIP.WallRegionCoverage.Results
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Deleting arbitrary labels beyond a protected region -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction

variable {E I F H : Type} {p a b n r x y h t : ℕ}
    {D : Link r → ℕ} {T : Relations.Rel F (Tracks.Mark D)} {q : F → H}
    {o : Site r} {X Y : Set (Site r)}

open Fringe

lemma dual_read [Fintype E] [Fintype I] (Z : Space E) {j : I → E} (inj : Injective j) :
    dual (copies Z j) ≤ copies (dual Z) j := by
  have eq := Mark.PanelDuality.dual_copies (V:=Z) (H:=∅) inj (fun _ ↦ Set.notMem_empty _)
  have emp : Block.center Z ∅ = Z := by ext; simp [Wing.mem_center_iff]
  rw [emp] at eq
  rw [eq]
  exact Submodule.map_mono inf_le_left

lemma cover [Fintype E] [Fintype I] {U : Space I} {Z : Space E} {S B : Set E}
    {j : I → E} (inj : Injective j) (retain : S ⊆ Set.range j) (sub : B ⊆ S)
    (safe : Protected Z S B) (price : distance U (copies Z j) ≤ b) :
    ∃ i : S → I, Brick.Covered U (project Z S) i (Subtype.val ⁻¹' B) b := by
  choose i hi using fun s : S ↦ retain s.property
  have eq : j ∘ i = Subtype.val := funext hi
  have one : Injective i := fun _ _ e ↦ Subtype.ext ((hi _).symm.trans
    ((congrArg j e).trans (hi _)))
  have core : copies (copies Z j) i = project Z S := by rw [copies_comp,eq]; rfl
  refine ⟨i,one,⟨copies Z j,price,?_⟩,?_⟩
  · rw [← core]
    exact (Minor.refl (U:=copies Z j)).has.read_inj one
  intro A dis
  refine ⟨U,_,.inl rfl,price,?_,?_⟩
  · rw [← copies_comp,core]
  rw [← copies_comp]
  change project (dual (project Z S)) A = project (copies (dual (copies Z j)) i) A
  apply le_antisymm
  · have k := dual_read (copies Z j) one
    rw [core] at k
    exact project_mono k A
  have k : copies (dual (copies Z j)) i ≤ copies (copies (dual Z) j) i :=
    Submodule.map_mono (dual_read Z inj)
  rw [copies_comp,eq] at k
  have agree := (protects Z S B sub safe A dis).2
  rw [← copies_comp] at agree
  exact (project_mono k A).trans_eq agree.symm

end Extraction

end GroupOptimization.GeneralDeltaIP.Astra.Disk
