import GeneralDeltaChallenges.ForestReference
import GeneralDeltaIP.Binary.Projection

/-! # Lifting the chart rows through the original rational space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable [Fintype E] [Fintype V] {P : Set E} {C : Charts T E}
    {L : Submodule ℚ (E → ℚ)}

theorem rank_columns (F : E → V → ℚ) : finrank ℚ (colSpan F) = finrank ℚ (rows F) := by
  have h := (rank_eq_finrank_span_row (Matrix.of F)).symm.trans
    (rank_eq_finrank_span_cols (Matrix.of F))
  exact h

omit [Fintype E] [Fintype V] in
theorem read_rows (F : E → V → ℚ) (P : Set E) :
    project (rows F) P = rows (fun e : P ↦ F e.val) := by
  rw [project,rows,StarRepair.generated,Submodule.map_span,← Set.range_comp]
  rfl

omit [Fintype E] [Fintype V] in
theorem lift_at (h : Common C L P d) (i : View) :
    ∃ B : E → V → ℚ, rows B ≤ L ∧ ∀ e ∈ C.domain i, B e = C.old i e := by
  have get (t : V) : ∃ x ∈ L, ∀ e ∈ C.domain i, x e = C.old i e t := by
    let y (e : E) := C.old i e t
    have mem : y ∈ rows (C.old i) := Submodule.subset_span ⟨t,rfl⟩
    obtain ⟨x,xL,hx⟩ := mem_project.mp (h.inside i (Submodule.mem_map_of_mem mem))
    exact ⟨x,xL,fun e he ↦ congrFun hx ⟨e,he⟩⟩
  choose x mem hit using get
  refine ⟨fun e t ↦ x t e,Submodule.span_le.mpr ?_,fun e he ↦ funext fun t ↦ hit t e he⟩
  rintro _ ⟨t,rfl⟩
  exact mem t

theorem reference : Reference := by
  intro V E _ _ T d C L P h
  choose B sub eq using lift_at h
  have piv : project (rows (C.old 0)) P = project (rows (B 0)) P := by
    rw [read_rows,read_rows]
    exact congrArg rows (funext fun e ↦ (eq 0 e (h.kept 0 e.property)).symm)
  have cost := h.cost
  rw [piv] at cost
  refine ⟨B 0,?_,?_⟩
  · intro i
    have dim := finrank_map_add_finrank_inf_ker L (restrictCoords ℚ P)
    have cmp := Submodule.finrank_mono (project_mono (sub 0) P)
    have val : finrank ℚ ↥(L ⊓ LinearMap.ker (restrictCoords ℚ P)) ≤ d := by
      unfold project at cost cmp
      omega
    have ker : rows (B i - B 0) ≤ L ⊓ LinearMap.ker (restrictCoords ℚ P) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      refine ⟨L.sub_mem (sub i (Submodule.subset_span ⟨t,rfl⟩))
        (sub 0 (Submodule.subset_span ⟨t,rfl⟩)),LinearMap.mem_ker.mpr ?_⟩
      funext e
      change B i e t - B 0 e t = 0
      rw [eq i _ (h.kept i e.property),eq 0 _ (h.kept 0 e.property),
        h.agree i _ e.property,sub_self]
    refine le_trans ?_ ((rank_columns (B i - B 0)).trans_le
      ((Submodule.finrank_mono ker).trans val))
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    dsimp only
    split
    next he =>
      rw [← eq i e he]
      exact Submodule.subset_span ⟨e,rfl⟩
    exact Submodule.zero_mem _
  rw [distance_comm,distance_of_le (sub 0)]
  have := finrank_project_le (rows (B 0)) P
  omega

end GroupOptimization.GeneralDeltaIP.ForestLift
