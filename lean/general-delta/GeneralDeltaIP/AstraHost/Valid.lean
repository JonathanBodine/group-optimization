import GeneralDeltaIP.AstraHost.Ternary
import GeneralDeltaIP.AstraHost.Spaces

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Correctness of the complete separator data -/

variable {m : ℕ}

namespace Shore

variable (S : Shore m)

theorem project_dir (j : Fin S.n) :
    S.data.proj *ᵥ S.H.col j = 0 ∨ ∃ i, Dir (S.data.proj *ᵥ S.H.col j) ((tri S.data.t S.k).col i) := by
  have key (Z : Finset (Fin S.n))
      (tu : (S.data.proj * ((S.part Z).fromCols S.data.T)).IsTotallyUnimodular) (hj : j ∈ Z) :
      S.data.proj *ᵥ S.H.col j = 0 ∨ ∃ i, Dir (S.data.proj *ᵥ S.H.col j) ((tri S.data.t S.k).col i) := by
    have ht : (S.data.proj * ((S.part Z).fromCols S.data.T)).submatrix id
        (Sum.inr : Fin (width S.k) → _) = tri S.data.t S.k := by
      rw [mul_fromCols,Data.T,← Matrix.mul_assoc,S.common_read',Matrix.one_mul]
      rfl
    obtain ⟨l,rfl⟩ := (show j ∈ Set.range (Z.orderEmbOfFin rfl) by simpa using hj)
    exact directions S.small tu _ ht (.inl l)
  by_cases h : j ∈ S.Y
  · apply key S.Y _ h
    rw [Data.proj]
    exact S.y_good.1.submatrix S.data.s id
  apply key S.Yᶜ _ (Finset.mem_compl.mpr h)
  exact S.xtu.submatrix Sum.inl id

theorem direction (j : Fin S.n) (h : (overQ S.H).col j ∈ S.joint S.Y) :
    ∃ i, Dir (S.H.col j) (S.data.T.col i) := by
  rw [← S.common] at h
  obtain ⟨z,hz⟩ := h
  have e : S.data.w *ᵥ S.data.proj *ᵥ S.H.col j = S.H.col j := by
    rw [mulVec_mulVec]
    have r : overQ (S.data.w * S.data.proj) *ᵥ (overQ S.H).col j = (overQ S.H).col j := by
      rw [← hz,mulVecLin_apply,mulVec_mulVec,← mapZ,Matrix.mul_assoc,S.common_read',Matrix.mul_one]
    ext i
    apply Int.cast_injective (α := ℚ)
    simpa [overQ,mulVec,dotProduct] using congrFun r i
  rcases S.project_dir j with zero|⟨i,hi⟩
  · rw [zero,mulVec_zero] at e
    exact (S.nz j e.symm).elim
  exact ⟨i,e ▸ hi.map S.data.w⟩

theorem valid : S.data.Valid where
  dim := S.full
  xsize := S.xsize
  ysize := S.ysize
  xsel := S.xsel
  ysel := S.ysel
  jsel _ := S.Yᶜ.orderEmbOfFin_mem _ _
  jin := (S.Yᶜ.orderEmbOfFin rfl).injective.comp (Replace.jin _ S.cut_tu)
  sin := Replace.sin _ S.cut_tu
  keptX := rfl
  keptY := fun _ ↦ S.keep
  invert := S.invert
  total := S.total
  det := S.det
  privateX := S.privateX
  common := S.common
  sideX := S.sideX
  sideY := S.sideY
  xtu := S.xtu
  ytu := S.y_good.1
  xunits := S.xunits
  yunits := S.y_good.2
  directions := S.direction

end Shore

end GroupOptimization.GeneralDeltaIP.Astra.Host
