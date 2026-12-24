import TrimodularIP.Toolkit.Complement
import TrimodularIP.Representatives.Components

/-! # Fundamental circuit graph components as common-circuit classes -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Circuits Representatives Sites Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {B S U : Set ι} {x y : ι → ℝ} {q r : ι → ℤ} {a b i j : ι}

/-- With column basis S, the fundamental circuit of i is characterized
by containment in S together with the one nonbasis index i. -/
def fundamental (V : Submodule ℝ (ι → ℝ)) (S : Set ι) (i j : ι) :=
  i ∉ S ∧ j ∈ S ∧ ∃ q, Circuit V q ∧ q i ≠ 0 ∧ q j ≠ 0 ∧ support q ⊆ insert i S

def component (V : Submodule ℝ (ι → ℝ)) (S : Set ι) (i : ι) : Set ι :=
  {j | Relation.EqvGen (fundamental V S) i j}

theorem component_sub (hv : UnitSpace V) (ha : ∀ i, ∃ x ∈ V, x i ≠ 0) :
    component V S i ⊆ piece V i := by
  intro j hj
  change Relation.EqvGen (fundamental V S) i j at hj
  induction hj with
  | rel a b h =>
    obtain ⟨_,_,q,hq,hi,hj,_⟩ := h
    exact ⟨q,hq,hi,hj⟩
  | refl a => exact piece_self hv (ha a)
  | symm _ _ _ ih => exact piece_symm ih
  | trans _ _ _ _ _ ih ik => exact piece_trans hv ih ik

variable (H : CoordBasis V B)

theorem fundamental_column (a : B) (h : coord H j a ≠ 0) :
    Relation.EqvGen (fundamental V Bᶜ) a.val j := by
  by_cases he : j = a.val
  · subst j;exact .refl _
  have hz (b : ι) (hne : b ≠ a.val) (hn : coord H b a ≠ 0) : b ∈ Bᶜ := by
    intro hh
    exact hn ((coord_spec H a).2.2 b hh hne)
  refine .rel _ _ ⟨fun h ↦ h a.property,hz j he h,(coord H).col a,(coord_spec H a).1,
    by rw [Matrix.col_apply,(coord_spec H a).2.1];decide,h,?_⟩
  intro b hb
  by_cases hne : b = a.val
  · exact .inl hne
  exact .inr (hz b hne hb)

theorem same_component (a : B) (h : coord H j a ≠ 0) :
    a.val ∈ component V Bᶜ i ↔ j ∈ component V Bᶜ i := by
  have he := fundamental_column H a h
  exact ⟨fun ha ↦ Relation.EqvGen.trans _ _ _ ha he,fun hj ↦
    Relation.EqvGen.trans _ _ _ hj (.symm _ _ he)⟩

include H

/-- Restrict any vector of the kernel to a component by masking the
coefficients in its coordinate expansion. -/
theorem restrict_component (hx : x ∈ V) (i : ι) :
    hide (component V Bᶜ i)ᶜ x ∈ V := by
  let A := component V Bᶜ i
  let y := hide Aᶜ x
  have eq : realMat (coord H) *ᵥ (fun a ↦ y a.val) = y := by
    ext j
    by_cases hj : j ∈ A
    · rw [show y j = x j from hide_of_notMem _ (by simpa using hj),
        ← congrFun (rebuild H hx) j]
      simp only [mulVec,dotProduct]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases hh : coord H j a = 0
      · simp [realMat,hh]
      have ha : a.val ∈ A := (same_component H a hh).mpr hj
      rw [show y a.val = x a.val from hide_of_notMem _ (by simpa using ha)]
    · rw [show y j = 0 from hide_of_mem _ hj]
      simp only [mulVec,dotProduct]
      refine sum_eq_zero fun a _ ↦ ?_
      by_cases hh : coord H j a = 0
      · simp [realMat,hh]
      have ha : a.val ∉ A := mt (same_component H a hh).mp hj
      rw [show y a.val = 0 from hide_of_mem _ ha,mul_zero]
  change y ∈ V
  exact eq ▸ coord_mem H (fun a ↦ y a.val)

theorem component_eq (hv : UnitSpace V) (ha : ∀ i, ∃ x ∈ V, x i ≠ 0) (i : ι) :
    component V Bᶜ i = piece V i := by
  refine Set.Subset.antisymm (component_sub hv ha) ?_
  rintro j ⟨q,hq,hi,hj⟩
  let A := component V Bᶜ i
  let y := hide Aᶜ (realVec q)
  have hs : support y ⊆ support (realVec q) := by
    intro k hk h
    change realVec q k = 0 at h
    exact hk (show y k = 0 by unfold y hide;split <;> first | assumption | rfl)
  have hy : y ≠ 0 := by
    have : i ∈ A := Relation.EqvGen.refl _
    exact fun h ↦ hi (by simpa [y,hide,this] using congrFun h i)
  have he := hq.elementary.minimal _ (restrict_component H hq.elementary.mem i) hy hs
  by_contra hn
  have : j ∈ support y := he.symm ▸ (show j ∈ support (realVec q) by simpa)
  exact this (hide_of_mem _ hn)


omit H

variable [Fintype κ] {T : Matrix κ ι ℤ}

/-- Components of the fundamental bipartite graph of any column basis
are exactly common-circuit classes. -/
theorem fundamental_components (ht : T.IsTotallyUnimodular) (h : ColumnBasis T S)
    (ha : ∀ i, ∃ x ∈ null T, x i ≠ 0) (i : ι) :
    component (null T) S i = piece (null T) i := by
  simpa only [compl_compl] using component_eq (complement ht h) (UnitSpace.of_null ht) ha i

/-- Restriction to any union of components is an endomorphism. This
gives the direct sum decomposition even for singleton components. -/
theorem fundamental_direct (ht : T.IsTotallyUnimodular) (h : ColumnBasis T S)
    (ha : ∀ i, ∃ x ∈ null T, x i ≠ 0) (hu : ∀ i ∈ U, component (null T) S i ⊆ U)
    (hx : x ∈ null T) : hide U x ∈ null T := by
  apply hide_components (UnitSpace.of_null ht) _ hx
  intro i hi
  rw [← fundamental_components ht h ha]
  exact hu _ hi

theorem fundamental_connected (ht : T.IsTotallyUnimodular) (h : ColumnBasis T S)
    (ha : ∀ i, ∃ x ∈ null T, x i ≠ 0) (i : ι) :
    TUKernel (inside (null T) (component (null T) S i)) ∧
    CircuitConnected (inside (null T) (component (null T) S i)) := by
  rw [fundamental_components ht h ha]
  exact ⟨equations (unit_inside (UnitSpace.of_null ht) _),connectedPiece (UnitSpace.of_null ht) _⟩

end GroupOptimization.TrimodularIP.Toolkit
