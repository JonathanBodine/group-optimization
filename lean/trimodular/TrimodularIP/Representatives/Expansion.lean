import TrimodularIP.Representatives.Copies

/-! # Expanding an internal gain with an exterior row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {h k r q : ι → ℤ} {p : ℕ} {D : Set ι}
  {x b : ι → ℝ} {δ β : ℝ}

def pad {A : Type} [Zero A] (κ : Type) (x : ι → A) : ι ⊕ κ → A := Sum.elim x 0

omit [Fintype κ] in
theorem graph_zero (κ : Type) (q : ι → ℤ) :
    graphVec (0 : κ → ι → ℤ) q = pad κ q := by
  ext j
  cases j <;> simp [pad]

omit [Fintype ι] [Fintype κ] in
theorem cast_pad (κ : Type) (q : ι → ℤ) : realVec (pad κ q) = pad κ (realVec q) := by
  ext j
  cases j <;> simp [pad]

theorem dot_pad {A : Type} [CommRing A] (κ : Type) [Fintype κ] (x y : ι → A) :
    pad κ x ⬝ᵥ pad κ y = x ⬝ᵥ y := by simp [pad,dotProduct,Fintype.sum_sum_type]

/-- The expansion data, before dropping trivial components. -/
structure Expansion (V : Submodule ℝ (ι → ℝ)) (D : Set ι) (F : κ → ι → ℤ)
    (p : ℕ) (h k r : ι → ℤ) : Prop where
  unit : UnitSpace V
  modulus : p = 2 ∨ p = 3
  copies : Copies F
  bound : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3
  character : Descends V D p h k
  positive : ∃ x ∈ V, support x ⊆ D ∧ ∀ j, 0 < realVec (F j) ⬝ᵥ x
  eval : ∀ v, realVec v ∈ V → (∑ j, F j ⬝ᵥ v) + r ⬝ᵥ hide D v = h ⬝ᵥ v

namespace Expansion

variable (e : Expansion V D F p h k r)
include e

theorem value (hq : realVec q ∈ V) :
    gain (internal ι κ) (pad κ r) ⬝ᵥ expandVec D F q = h ⬝ᵥ q := by
  rw [gain,add_dotProduct,indicator_dot,← e.eval q hq]
  congr 1
  · simp [internal]
  · simp [dotProduct,pad,Fintype.sum_sum_type]

theorem character' :
    Descends (expanded V D F) (internal ι κ) p (gain (internal ι κ) (pad κ r)) (pad κ k) := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := latticeLift (e.copies.unit e.unit) hw
  obtain ⟨v,hv,rfl⟩ := graph_lattice hu
  change pad κ k ⬝ᵥ hide _ (expandVec D F v) ≡ gain _ _ ⬝ᵥ expandVec D F v [ZMOD p]
  rw [hide_expand,graph_zero,dot_pad,e.value hv]
  exact e.character v hv

theorem setup :
    ColoringSetup (expanded V D F) (internal ι κ) p (pad κ r) := by
  refine ⟨unit_project (e.copies.unit e.unit) _,e.modulus,?_,?_,?_,?_⟩
  · rintro (i|i) hi
    · exact (internal_left _ hi).elim
    · rfl
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := project_lift (e.copies.unit e.unit) hw
    obtain ⟨v,hv,rfl⟩ := graph_lattice hu.elementary.mem
    change |gain _ _ ⬝ᵥ expandVec D F v| ≤ _
    rw [e.value hv]
    exact e.bound _ (e.copies.circuit hu)
  · obtain ⟨x,hx,hs,hpos⟩ := e.positive
    let y := hide (Sum.inl '' D) (graphMap F x)
    have left (i) : y (.inl i) = 0 := by simpa [y,hide] using congrFun (hide_eq_zero.mpr hs) i
    have right (j) : 0 < y (.inr j) := by simpa [y,hide] using hpos j
    refine ⟨y,hide_mem _ (graphMap_mem F hx),?_,?_⟩
    · rintro (i|j)
      · exact (left i).ge
      · exact (right j).le
    · ext i
      cases i with
      | inl i => simp [mem_support,left]
      | inr j => simp [mem_support,(right j).ne']
  · intro w hw
    exact e.character'.vanish (mem_inside.mp hw).1 (by simpa using (mem_inside.mp hw).2)

end Expansion

end GroupOptimization.TrimodularIP.Representatives
