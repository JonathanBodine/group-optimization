import GeneralDeltaChallenges.ReturnCut
import GeneralDeltaIP.CylinderTest.Results
import GeneralDeltaIP.LinkedShort.Results
import GeneralDeltaIP.TransportAnnulus.Results
import GeneralDeltaIP.TransportPairs.Results
import GeneralDeltaIP.ReturnTest.Results

/-! # Uniform repair bounds and their return to the original test -/

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Relations PairRepair Exterior Transport Cylinder

private theorem raise {E M : Type} [Fintype E] [Fintype M] {T : Relations.Rel E M}
    {r e : ℕ} (h : repair T r) (le : r ≤ e) : repair T e := by
  obtain ⟨R,even,gen,cost⟩ := h
  exact ⟨R,even,gen,cost.trans le⟩

theorem uniform : Uniform := by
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

theorem returnFan : ReturnFan := by
  rintro E M N J _ _ _ _ k e m price T v D A B P q inj dis
    ⟨F,G,H,I,_,_,_,_,U,a,b,p,u,keep,eq,fan⟩
  apply vertex T v D A B P q u e inj dis keep
  rw [eq]
  exact edgeTransfer U a b p e (price.fan U fan)

theorem returnDisk : ReturnDisk := by
  intro E J _ _ k e m n l price T i v D A B P q spec inj dis cut
  rcases cut with fan | ⟨F,G,I,_,_,_,d,U,a,b,p,u,keep,eq,ann,cyl⟩
  · exact Or.inl (returnFan price T v D A B P q inj dis fan)
  apply both T i v D A B P q u e spec inj dis keep
  rw [eq]
  obtain ⟨onVertices,onGaps⟩ := annularTransfer U a b p e cyl.1 ann
  exact (price.disk U cyl).imp onVertices onGaps

end GroupOptimization.GeneralDeltaIP.ReturnTest
