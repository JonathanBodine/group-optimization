import GeneralDeltaIP.InteriorContract.Results
import GeneralDeltaIP.InteriorDraw.Results
import GeneralDeltaIP.InteriorNested.Results
import GeneralDeltaIP.InteriorRoot.Results
import GeneralDeltaIP.GridDual.Results
import GeneralDeltaIP.GridOpp.Dual

/-! # Contracting a spanning forest rooted in the inner grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem drawing : Drawing := by
  rintro E _ _ m ⟨V,_,a,z,rfl⟩ minor
  obtain ⟨P,f,inj,off,read⟩ := (readMinor _ _).mp minor
  let q := signatures a z P
  let W := Bits {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0}
  let r : Edge (m+4) → ↥(Pᶜ : Set E) := fun i ↦ ⟨f i,off i⟩
  refine ⟨Pᶜ,W,inferInstance,q ∘ a ∘ Subtype.val,q ∘ z ∘ Subtype.val,?_,?_⟩
  · rw [sectionSpace,compl_compl]
    exact (contract a z P (Subtype.val : ↥(Pᶜ : Set E) → E)).1
  obtain ⟨l,t,il,it,links⟩ := draw _ _ ((contract a z P f).1.symm.trans read)
  have ir : Injective r := fun _ _ e ↦ inj (congrArg Subtype.val e)
  exact ⟨r ∘ l,t,ir.comp il,it,links⟩

theorem spanDrawing : SpanDrawing := by
  rintro E V _ a z m ⟨l,t,il,it,links⟩
  obtain ⟨P,r,back,same,eq⟩ := rooted a z t it
  have see (e) : join (r ∘ a) (r ∘ z) (l e) (left e) (right e) := by
    rcases links e with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨(congrArg r x).trans (back _),(congrArg r y).trans (back _)⟩
    exact .inr ⟨(congrArg r x).trans (back _),(congrArg r y).trans (back _)⟩
  have off (e) : l e ∉ P := by
    intro hit
    have h : (r ∘ a) (l e) = (r ∘ z) (l e) := same _ hit
    rcases see e with ⟨x,y⟩|⟨x,y⟩
    · exact ends_ne e (x.symm.trans (h.trans y))
    exact ends_ne e (y.symm.trans (h.symm.trans x))
  exact ⟨Pᶜ,_,_,eq,(fun e ↦ ⟨l e,off e⟩),
    fun _ _ h ↦ il (congrArg Subtype.val h),see⟩

theorem opposite : Opposite := by
  intro E _ U m graph minor
  obtain ⟨S,V,_,a,z,drawn,inside⟩ := drawing _ _ graph (minor.dual.trans (dualGrid (m+4)))
  obtain ⟨T,span⟩ := spanDrawing a z m inside
  refine chordsInside U S m ⟨T,?_⟩
  rwa [dual_project,dual_project,drawn]

end GroupOptimization.GeneralDeltaIP.Interior
