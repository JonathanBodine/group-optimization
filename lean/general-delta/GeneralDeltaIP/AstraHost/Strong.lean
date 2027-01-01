import GeneralDeltaIP.AstraHost.Public

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # Rank separations imply the required connectivity relative to the public space -/

namespace Board

variable {m : ℕ} (B : Board m)

theorem rank_mod (X : Finset (Fin B.n)) :
    rk (overQ B.H) X = finrank (ZMod 2) (lin (B.c '' (X : Set (Fin B.n)))) := by
  have h : (X : Set (Fin B.n)) ⊆ (columnMatroid B.H).E := by simp
  exact (rank_columns (findingSeparation_aux_rational_rep B.tu) h).symm.trans
    (rank_columns (findingSeparation_aux_rep B.H) h)

theorem spans : lin B.S = ⊤ := by
  have h := B.rank_mod Finset.univ
  rw [rk_univ,B.rank,Finset.coe_univ,Set.image_univ] at h
  exact Submodule.eq_top_of_finrank_eq (h.symm.trans (by simp))

theorem fills : whole B.S B.Q = ⊤ := by rw [Terminal.whole,B.spans,sup_top_eq]

theorem strong (none : Earlier (overQ B.H) 3) : Strong B.S B.Q := by
  intro X _ miss
  let P := whole (B.S \ X) B.Q
  have dim : finrank (ZMod 2) P < B.d := by
    rw [B.fills] at miss
    have h := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (le_top : P ≤ ⊤) miss)
    simpa [P] using h
  have large : 3 ≤ finrank (ZMod 2) P :=
    B.large.trans (B.qdim.ge.trans (Submodule.finrank_mono le_sup_left))
  have all : lin X ⊔ P = ⊤ := by
    rw [← B.spans]
    refine le_antisymm (by rw [B.spans]; exact le_top) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases a : x ∈ X
    · exact (show lin X ≤ lin X ⊔ P from le_sup_left) (Submodule.subset_span a)
    exact (show lin (B.S \ X) ≤ lin X ⊔ P from le_sup_right.trans le_sup_right)
      (Submodule.subset_span ⟨hx,a⟩)
  have eq : B.d + finrank (ZMod 2) (boundary X (B.S \ X) B.Q) = finrank (ZMod 2) (lin X) + finrank (ZMod 2) P := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (lin X) P
    rw [all] at e
    simp at e
    exact e
  let U := B.V ∪ (B.S \ X)
  have hu : U ⊆ B.S := Set.union_subset B.contains Set.sdiff_subset
  let Y := (B.c ⁻¹' U).toFinset
  have right : rk (overQ B.H) Y = finrank (ZMod 2) P := by
    rw [B.rank_mod,show (Y : Set _) = B.c ⁻¹' U from Set.coe_toFinset _,
      Set.image_preimage_eq_of_subset hu]
    unfold U lin
    rw [Submodule.span_union]
    rfl
  have left : rk (overQ B.H) Yᶜ ≤ finrank (ZMod 2) (lin X) := by
    rw [B.rank_mod]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨j,hj,rfl⟩
    by_contra h
    exact Finset.mem_compl.mp hj (Set.mem_toFinset.mpr
      (show B.c j ∈ U from .inr ⟨⟨j,rfl⟩,h⟩))
  by_contra! lt
  have le : order (overQ B.H) Y ≤ finrank (ZMod 2) (boundary X (B.S \ X) B.Q) := by
    rw [order,right,B.rank]
    omega
  apply none _ (le.trans_lt lt) Y
  refine ⟨by omega,?_,rfl⟩
  rw [order,right,B.rank]
  have pos : 0 < rk (overQ B.H) Yᶜ := by
    by_contra! no
    have h := B.rank_mod Yᶜ
    have bot : lin (B.c '' (Yᶜ : Finset _) : Set _) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have e : lin (B.c '' (Y : Set _)) ⊔ lin (B.c '' (Yᶜ : Finset _)) = ⊤ := by
      rw [lin,lin,← Submodule.span_union,← Set.image_union,Finset.coe_compl,Set.union_compl_self,Set.image_univ]
      exact B.spans
    rw [bot,sup_bot_eq] at e
    rw [B.rank_mod,e] at right
    simp at right
    omega
  omega

end Board

end GroupOptimization.GeneralDeltaIP.Astra.Host
