import GeneralDeltaChallenges.SurfaceBand
import GeneralDeltaIP.SurfacePin.Results
import GeneralDeltaIP.SurfacePinLaw.Results
import GeneralDeltaIP.SurfaceFlat.Results
import GeneralDeltaIP.SurfaceExtend.Results
import GeneralDeltaIP.SurfaceShrink.Results
import GeneralDeltaIP.SurfaceIdentify.Results
import GeneralDeltaIP.SurfaceDelete.Results

/-! # Preserving annular presentations and their seams under minors -/

namespace GroupOptimization.GeneralDeltaIP.Surface

theorem pin : Pin := pinOf pinLaw pinFlat

theorem shrink : Shrink := shrinkOf extend

theorem minorOf (forest : Forest) : Minor := by
  rintro E V _ m n a b H p y C ⟨F,inst,c,d,q,r,data,seams⟩ K P S g
    keep sub dis idn sep base ind support
  obtain ⟨A,ap,sa,ident,free⟩ := forest a b P S g idn base ind
  have part : K ∪ A ⊆ H := Set.union_subset keep (ap.trans sub)
  obtain ⟨f,faces⟩ := representatives c d (H \ (K ∪ A))
  have reduced := delete data part faces
  have pinned := pin reduced Set.subset_union_right ident free sep
  have eq : (K ∪ A) \ A = K := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.1.resolve_right h.2
    exact fun _ h ↦ ⟨Or.inl h,fun ha ↦ Set.disjoint_left.mp dis h (ap ha)⟩
  rw [eq] at pinned
  refine ⟨F,inst,f ∘ c,f ∘ d,f ∘ q,f ∘ r,pinned,?_⟩
  intro L hl
  have retain : L ∩ H ⊆ K ∪ A := (support L hl).trans
    (Set.union_subset_union Set.Subset.rfl sa)
  obtain ⟨w,left,right,edge⟩ := seamDelete part faces (seams L hl) retain
  exact ⟨w,left,right,fun e he ↦ edge e (Or.inl he)⟩

theorem discard : Discard := by
  rintro E V _ m n a b H p y C ⟨F,inst,c,d,q,r,data,seams⟩ k j iso
  refine ⟨F,inst,c,d,q ∘ j,r,shrink data j iso,?_⟩
  intro L hl
  obtain ⟨w,left,right,edge⟩ := seams L hl
  exact ⟨w,funext fun i ↦ congrFun left (j i),right,edge⟩

end GroupOptimization.GeneralDeltaIP.Surface
