import GeneralDeltaChallenges.ForestLocal

/-! # Normalizing local matrices on the same tree edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem install_of (readSign : Columns) (change : Switch) (adaptSign : Adapt)
    (norm : Normalize) : Install := by
  intro V E _ T a z P X valid links sig
  obtain ⟨p,q,sp,sq,rfl⟩ := (readSign T a z links X).mp sig
  obtain ⟨r,x,y,sr,sx,sy,ident,eq⟩ := change T a z P p q valid sp sq
  obtain ⟨f,g,sf,sg,absent,same⟩ := adaptSign T a z r x y valid sx sy
  refine ⟨r,f,g,sr,sf,sg,absent,?_,?_⟩
  · intro t
    rw [same]
    exact ident t
  rw [same,norm T a z r x y valid sr,eq]

theorem common_of_pivots {V E : Type} [Fintype V] [Fintype E] {T : Tree V}
    {d : ℕ} (full : PivotRank) (C : Charts T E) (P : Basis T C.u C.v)
    (L : Submodule ℚ (E → ℚ)) (X : View → E → V → ℚ) (h : Local T C.u C.v P C.R L X d)
    (ident : ∀ i, Identity T C.u C.v P (C.A i) (fun e ↦ C.a e i) (fun e ↦ C.b e i))
    (eq : ∀ i, rows (C.old i) = rows (X i)) : Common C L (Set.range P.atEdge) d := by
  constructor
  · rintro i _ ⟨t,rfl⟩
    exact h.fixed t i
  · rintro i _ ⟨t,rfl⟩
    exact (ident i t).trans (ident 0 t).symm
  · intro i
    rw [eq]
    exact h.inside i
  have pivot : finrank ℚ (project (rows (C.old 0)) (Set.range P.atEdge)) =
      finrank ℚ (rows (C.old 0)) := full _ _ _ P _ _ _ (ident 0)
  rw [pivot,eq]
  exact h.cost

theorem glue_of (readSign : Columns) (norm : Normalize) (setUp : Install)
    (full : PivotRank) (matchAll : Resolve) : Glue := by
  intro V E _ _ d T a z P R L X h
  choose r x y sr sx sy missing ident eq using
    fun i ↦ setUp T a z P (X i) h.valid h.links (h.signed i)
  let C : Charts T E := {
    A := r
    R := R
    u := a
    v := z
    a := fun e i ↦ x i e
    b := fun e i ↦ y i e
    signed := sr
    left := fun e i ↦ sx i e
    right := fun e i ↦ sy i e
    seen := h.seen
    missing := by
      intro e
      by_cases ok : a e ∈ live T ∧ z e ∈ live T
      · exact Or.inl (h.internal e ok.1 ok.2)
      exact Or.inr (funext fun i ↦ (missing i e).resolve_left ok) }
  have common := common_of_pivots full C P L X h ident eq
  obtain ⟨w,p,q,sw,sp,sq,cmp⟩ := matchAll C L _ common h.root
  refine ⟨_,(readSign _ _ _ h.links _).mpr ⟨p,q,sp,sq,rfl⟩,?_⟩
  rw [← norm T a z w p q h.valid sw]
  exact cmp

end GroupOptimization.GeneralDeltaIP.ForestLift
