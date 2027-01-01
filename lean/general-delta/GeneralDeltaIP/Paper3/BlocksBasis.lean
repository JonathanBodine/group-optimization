import GeneralDeltaChallenges.Paper3Blocks

/-!
# Basis readouts and spans in a cluster test
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K E I : Type} [Field K]
  {M : Matrix I E K} {H S T X Y : Set E} {a : E → E → K}

theorem col_mem {i : E} (h : i ∈ X) : M.col i ∈ cols M X :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem cols_le {U : Submodule K (I → K)} (h : ∀ x ∈ X, M.col x ∈ U) :
    cols M X ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

theorem cols_mono (M : Matrix I E K) (h : X ⊆ Y) : cols M X ≤ cols M Y :=
  cols_le (fun _ hx ↦ col_mem (h hx))

variable [Fintype E]

theorem rank_le (M : Matrix I E K) (X : Set E) : finrank K (cols M X) ≤ X.ncard := by
  have : Module.Finite K (cols M X) :=
    Module.Finite.span_of_finite K ((Set.toFinite X).image _)
  exact (finrank_span_le_ncard (M.col '' X) ((Set.toFinite X).image _)).trans Set.ncard_image_le

structure Coeff (M : Matrix I E K) (X : Set E) (a : E → E → K) : Prop where
  expand : ∀ y, ∑ x ∈ X.toFinset, a x y • M.col x = M.col y
  unit : ∀ x ∈ X, ∀ y ∈ X, a x y ≠ 0 ↔ x = y

theorem Coeff.build (h : Coeff M X a) {y : E} {U : Submodule K (I → K)}
    (all : ∀ x ∈ X, a x y ≠ 0 → M.col x ∈ U) : M.col y ∈ U := by
  rw [← h.expand y]
  apply U.sum_mem
  intro x hx
  by_cases nz : a x y ≠ 0
  · exact U.smul_mem _ (all x (Set.mem_toFinset.mp hx) nz)
  simp [not_not.mp nz]

theorem Coeff.solve (h : Coeff M X a) {x y : E} {U : Submodule K (I → K)}
    (hx : x ∈ X) (hy : M.col y ∈ U) (nz : a x y ≠ 0)
    (all : ∀ z ∈ X, a z y ≠ 0 → z ≠ x → M.col z ∈ U) : M.col x ∈ U := by
  have eq := h.expand y
  rw [← Finset.sum_erase_add _ _ (Set.mem_toFinset.mpr hx)] at eq
  rw [← U.smul_mem_iff nz,eq_sub_iff_add_eq'.mpr eq]
  apply U.sub_mem hy
  apply U.sum_mem
  intro z hz
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
  by_cases good : a z y ≠ 0
  · exact U.smul_mem _ (all z (Set.mem_toFinset.mp mem) good ne)
  simp [not_not.mp good]

variable [Fintype I]

theorem spanning_size (M : Matrix I E K) (span : cols M X = ⊤) :
    Fintype.card I ≤ X.ncard := by
  have b := rank_le M X
  rwa [span,finrank_top,Module.finrank_pi] at b

theorem coefficients (M : Matrix I E K) (span : cols M X = ⊤)
    (size : X.ncard ≤ Fintype.card I) : ∃ a, Coeff M X a := by
  let v : X → I → K := fun x ↦ M.col x.val
  have full : ⊤ ≤ Submodule.span K (Set.range v) := by
    change ⊤ ≤ Submodule.span K (Set.range fun x : X ↦ M.col x.val)
    rw [← Set.image_eq_range]
    exact span.ge
  have count : Fintype.card X = finrank K (I → K) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Module.finrank_pi]
    exact le_antisymm size (spanning_size M span)
  let B := Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank full count) full
  have be (j : X) : B j = M.col j.val := Module.Basis.mk_apply _ _ _
  let a (x y : E) := if hx : x ∈ X then B.repr (M.col y) ⟨x,hx⟩ else 0
  refine ⟨a,⟨?_,?_⟩⟩
  · intro y
    rw [← Finset.sum_set_coe]
    refine Eq.trans ?_ (B.sum_repr (M.col y))
    apply Finset.sum_congr rfl
    intro j _
    simp only [a,dite_eq_left j.property,be]
  intro x hx y hy
  have b : B ⟨y,hy⟩ = M.col y := be _
  simp only [a,dite_eq_left hx,← b,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases eq : x = y
  · subst x
    simp
  simp [Subtype.ext_iff,eq,Ne.symm eq]

omit [Fintype E] in
theorem all_physical {p : I → E} (ident : Identity M p) :
    cols M (Set.range p) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [← (Pi.basisFun K I).sum_repr x]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.basisFun_apply,← ident i]
  exact Submodule.smul_mem _ _ (col_mem (Set.mem_range_self _))

theorem exists_empty {p : I → E} (ident : Identity M p) (inside : Set.range p ⊆ H) :
    Witness M H ∅ ∅ 0 (Set.range p) := by
  have top := all_physical ident
  refine ⟨inside,by simp,by simp,?_,by rwa [Set.union_empty],by rwa [Set.union_empty]⟩
  rw [add_zero]
  apply le_antisymm _ (spanning_size M top)
  rw [← Set.image_univ]
  exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
