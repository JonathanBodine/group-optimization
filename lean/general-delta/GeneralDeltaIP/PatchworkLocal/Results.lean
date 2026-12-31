import GeneralDeltaIP.PatchworkCompatible.Results
import GeneralDeltaIP.PatchworkProject.Results
import GeneralDeltaIP.PatchworkSection.Results
import GeneralDeltaIP.PatchworkExterior.Results
import GeneralDeltaIP.PatchworkFlags.Results

/-! # A single square passes both regularity tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

theorem third : Third := by
  intro F H _ _ r k a b s m D T q B o tall big few good
  obtain ⟨x,y,n,pos,size,slots⟩ := Patchwork.place r k a b s m good.2.2.2.2.2.1 big
  obtain ⟨disN,disM,home,edges,disjoint⟩ := compatible r k a b s D T q B o x y n good slots
  have proj := splitProjections _ _ T q (.inl o) _ _ _ good.1 good.2.1 good.2.2.1.1
    disN disM home edges
  have sec := splitSections _ _ T q (.inl o) _ _ _ good.1 good.2.1 good.2.2.1.1
    disN disM home edges (exterior r k y n D x o tall good.2.2.2.1 (fun i ↦ (slots.1 i).1))
  obtain ⟨i,both⟩ := selection _ m _ disjoint proj sec few
  exact ⟨x i,y,n,size,smaller r k a b s D T q B o _ _ _ good pos
    (slots.1 i).1 (slots.1 i).2,both⟩

end GroupOptimization.GeneralDeltaIP.Patchwork
