import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexLocalityHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {p b α : ℕ} (A : Central p b α)

theorem apexCentralSpaces_aux_sub : A.Hc.edges ⊆ A.H.edges := by
  intro e he
  obtain ⟨l,hl,_,i,hi,rfl⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨_,hlen,_,hs⟩ := A.subwall.2.2.2.2.2.2 l hl
  have hm := apexLocality_aux_link A hl
  exact Set.mem_iUnion₂.mpr ⟨_,hm.1,hm,i,hi.trans_eq hlen,(hs i hi).symm⟩

theorem apexCentralSpaces_aux_ext (x : A.E → ZMod 2) :
    Set.EqOn (A.extend (read (ZMod 2) (Subtype.val : A.R → A.E) x)) x A.R := by
  intro i hi
  simp [Central.extend,hi,read]

end
end GroupOptimization.DeltaModularIP
end
