import GeneralDeltaIP.ReadingPacking.Results
import GeneralDeltaIP.ReadingKernel.Results
import GeneralDeltaIP.ReadingGround.Results

/-! # From rows to directed edges on the two sheets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem drawing {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)
    (h : ∀ e, Simple (row A e)) : Nonempty (Drawing A) := by
  have existsForm (e : Fin N) : ∃ u v, Form u v (A e) := by
    have ok : Simple (A e) := h (e,true)
    rcases ok with eq|⟨i,eq⟩|⟨i,j,ne,eq⟩
    · rw [eq]
      exact ⟨_,_,.zero⟩
    · rw [eq]
      exact ⟨_,_,.one i⟩
    rw [eq]
    exact ⟨_,_,.two i j ne⟩
  choose u v rows using existsForm
  exact ⟨⟨u,v,rows⟩⟩

theorem representation : Representation := by
  rintro q N X z ⟨B,rfl,rfl,h⟩
  obtain ⟨P⟩ := drawing B.A h.simple
  obtain ⟨r,root⟩ := ground _ P _ h.left
  exact ⟨r,N,B.proj,rfl,Site B.m,inferInstance,P.wire,kernel B P h.left,root,packing _ P h.packing⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
