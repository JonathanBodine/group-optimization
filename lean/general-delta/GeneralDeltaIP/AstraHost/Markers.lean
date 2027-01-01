import GeneralDeltaIP.AstraHost.Merge

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Signed marks for the merged site -/

variable {k : ℕ}

def three (t : Bool) (k : ℕ) : Mat ℤ k 3 :=
  fun i j ↦ if h : j.val < width k then tri t k i ⟨_,h⟩ else 0

theorem three_in (hk : k ≤ 2) (t : Bool) (i : Fin (width k)) :
    ∃ j, (tri t k).col i = (three t k).col j := by
  have size : width k ≤ 3 := by interval_cases k <;> decide
  refine ⟨i.castLE size,?_⟩
  ext
  simp [three]

theorem three_out (t : Bool) (j : Fin 3) : RepresentsDir (tri t k) ((three t k).col j) := by
  by_cases h : j.val < width k
  · exact .inr ⟨⟨_,h⟩,.inl (by ext; simp [three,h])⟩
  exact .inl (by ext; simp [three,h])

theorem three_shape (t : Bool) (hk : k ≤ 2) : Shape (three t k) := by
  interval_cases k
  · left
    constructor <;> ext i <;> exact i.elim0
  · left
    exact ⟨rfl,rfl⟩
  right
  refine ⟨fun h ↦ one_ne_zero (α := ℤ) (congrFun h 0),
    fun h ↦ one_ne_zero (α := ℤ) (congrFun h 1),?_,
    if t then -1 else 1,by cases t <;> simp,?_⟩
  · rintro (h|h) <;> exact one_ne_zero (α := ℤ) (congrFun h 0)
  ext i
  fin_cases i <;> cases t <;> rfl

namespace Stage

variable (S : Stage)

abbrev merged := slots S.D.s * three S.D.t S.k

theorem merged_shape : Shape S.merged :=
  push_shape (three_shape _ S.small) (L := (slots S.D.s)ᵀ)
    (by rw [← Matrix.mul_assoc,slots_id S.shore.valid.sin,Matrix.one_mul])

theorem merged_marked (j : Fin 3) : RepresentsDir S.board.H (S.merged.col j) := by
  apply S.represent
  have e : S.D.R * S.D.T = slots S.D.s * tri S.D.t S.k := by
    rw [Data.T,← Matrix.mul_assoc,S.shore.common_read]
  rw [merged,col_mul_eq_mulVec_col,Data.yPlus,mul_fromCols,e]
  exact (three_out S.D.t j).lift _ fun i ↦ .inr ⟨.inr i,.inl rfl⟩

theorem merged_reads {v : Fin S.k → ℤ} (hv : RepresentsDir (tri S.D.t S.k) v) :
    RepresentsDir S.merged (slots S.D.s *ᵥ v) := by
  apply hv.lift
  intro i
  obtain ⟨j,e⟩ := three_in S.small S.D.t i
  rw [e]
  exact as_col _

end Stage

end GroupOptimization.GeneralDeltaIP.Astra.Host
