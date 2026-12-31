import GeneralDeltaIP.GroupCopies.Basic

/-! # Adding physical copies of all marks

The physical projection now reads the complete original word. Its
duplicate labels introduce no new sections, so both clean maxima are
unchanged. An enlargement can then be projected back to the old labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block Module Function Replication
open scoped Classical

namespace Duplicate

variable {E M : Type}

def index : (E ⊕ M) ⊕ M → E ⊕ M := Sum.elim id Sum.inr

theorem surj : Surjective (index (E := E) (M := M)) := fun i ↦ ⟨.inl i,rfl⟩

theorem faithful (T : Rel E M) : Faithful (copies T index) := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
  exact congrArg (read (ZMod 2) index) (show x = y from h)

theorem clean (L : Rel E M) : Clean (copies L index) ↔ Clean L := by
  constructor
  · intro h x hx ne
    refine h _ (mem_copies.mpr ⟨x,hx,rfl⟩) ?_
    intro zero
    exact ne (read_injective surj (zero.trans (map_zero _).symm))
  rintro h _ ⟨x,hx,rfl⟩ ne
  exact h _ hx (fun eq ↦ ne (by rw [eq,map_zero]))

theorem support_eq (L : Rel E M) : active (copies L index) = active L := by
  ext i
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,nz⟩
    exact ⟨x,hx,nz⟩
  rintro ⟨x,hx,nz⟩
  exact ⟨_,mem_copies.mpr ⟨x,hx,rfl⟩,nz⟩

theorem rank (L : Rel E M) :
    finrank (ZMod 2) (copies L index) = finrank (ZMod 2) L :=
  (Submodule.equivMapOfInjective _ (read_injective surj) L).finrank_eq.symm

theorem maximum [Fintype E] [Fintype M] {T : Rel E M} {s r : ℕ} (mx : Maximum T s r) :
    Maximum (copies T index) s r := by
  obtain ⟨⟨L,⟨S,rfl⟩,hc,hs,hr⟩,bound⟩ := mx
  constructor
  · refine ⟨copies (center T S) index,⟨index ⁻¹' S,?_⟩,(clean _).mpr hc,
      (rank _).trans hs,by rwa [support_eq]⟩
    rw [center_read,Set.image_preimage_eq _ surj]
  rintro _ ⟨P,rfl⟩
  rw [center_read,clean,rank,support_eq]
  exact bound _ ⟨_,rfl⟩

end Duplicate

open Duplicate in
theorem addCopies : AddCopies := by
  intro solve E M _ _ T s r even mx
  have ev : EvenMarks (copies T index) := by
    rintro _ ⟨x,hx,rfl⟩
    exact even x hx
  obtain ⟨W,sub,le,pairing⟩ := solve _ _ _ ev (faithful T) (maximum mx)
  rw [rank] at le
  let f : E → E ⊕ M := Sum.inl
  refine ⟨copies W (Sum.map f id),?_,(Submodule.finrank_map_le _ _).trans le,pairing.read f⟩
  intro x hx
  refine mem_copies.mpr ⟨_,sub (mem_copies.mpr ⟨x,hx,rfl⟩),?_⟩
  funext i
  cases i <;> rfl

end GroupOptimization.GeneralDeltaIP.Relations
