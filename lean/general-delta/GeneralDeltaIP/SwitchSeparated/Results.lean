import GeneralDeltaIP.SwitchInside.Results
import GeneralDeltaIP.SwitchBoundary.Results
import GeneralDeltaIP.SwitchExposure.Results
import GeneralDeltaIP.SwitchInterior.Results
import GeneralDeltaIP.SwitchSparse.Results

/-! # An obstruction to large separated lower witnesses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

theorem Mobile.mono (test : Mobile a z S n) (small : m ≤ n) : Mobile a z S m := by
  intro R J _ _ bound
  exact test (bound.trans small)

theorem obstruct : Obstruct := by
  intro m
  obtain ⟨h,n,inside⟩ := interiorBound m
  obtain ⟨d,k,outside⟩ := sparseBound m
  refine ⟨max h d,n,4*k+1,?_⟩
  intro F V E _ _ _ a z T X Y H faithful even exclude sep shows flexible
  obtain ⟨I,inst,A,size,ev,minor,left,right⟩ := readBasis a z T X Y H Y.ncard faithful even shows
  have ex : ¬ HasMinor (system a z A) (Clique.gradient m) := fun hit ↦ exclude (minor.trans hit)
  rcases flexible with ⟨Z,sub,large,test⟩|⟨x,inj,sub,F,W,f,w,l,r,o,q,u,fixed,test,steps⟩
  · exact (not_le.mpr large) (insideBound m h n inside a z A X Y Z ev ex left right size
      sep sub (test.mono (le_max_left ..)))
  · have bound := borderBound m d k outside a z A X Y x ev ex left right size inj sub
      ⟨F,W,f,w,l,r,o,q,u,fixed,test.mono (le_max_right ..),steps⟩
    simp at bound

end GroupOptimization.GeneralDeltaIP.Switch
