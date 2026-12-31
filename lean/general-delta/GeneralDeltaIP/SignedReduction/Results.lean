import GeneralDeltaChallenges.SignedReduction
import GeneralDeltaIP.ReadingProgram.Inverse
import GeneralDeltaIP.Regularity.Closure
import GroupOptimization.TU.NetworkMatrices

/-! # Grounded signed readings reduce to incidence matrices

An integral left inverse preserves column rank modulo two. Consequently
the binary column span already fills the saturated reduction. Modulo
two the signs disappear, so each column of the transpose lifts to an
oriented arc with the extra root row deleted.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Module Saturation Polyhedra
open Stable.Box (act)

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}

theorem readingRank {R : Matrix (Fin m) (Fin n) ℤ} (left : R * A = 1)
    (K : Type) [Field K] : (A.map (Int.castRingHom K)).rank = m := by
  let f := Int.castRingHom K
  have h := rank_mul_le_right (R.map f) (A.map f)
  rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact le_antisymm (by simpa [f] using (A.map f).rank_le_card_width) (by simpa [f] using h)

private theorem saturated {R : Matrix (Fin m) (Fin n) ℤ} (left : R * A = 1) :
    Binary.rowSpace Aᵀ = modTwo (Cap.rowSpace Aᵀ) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_modTwo.mpr ⟨Aᵀ i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  rw [finrank_modTwo, Binary.rowSpace, Cap.rowSpace, transpose_map, transpose_map,
    row_transpose, row_transpose, ← rank_eq_finrank_span_cols, ← rank_eq_finrank_span_cols,
    readingRank left, readingRank left]

/-- Use a root loop for a zero row and a root arc for a unary reading. -/
private theorem arc {v : Fin m → ℤ} (simple : Simple v) :
    ∃ a b : Fin (m+1), ∀ j : Fin m,
      (((if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) : ℤ) : ZMod 2) =
        (v j : ZMod 2) := by
  have one : (-1 : ZMod 2) = 1 := by decide
  have signed (i : Stable.Clause.Literal (Fin m)) (j : Fin m) :
      (unit i j : ZMod 2) = if i.1 = j then 1 else 0 := by
    cases h : i.2 <;> simp [unit,act,h,one,eq_comm]
  rcases simple with rfl | ⟨i,rfl⟩ | ⟨i,k,_,rfl⟩
  · exact ⟨0,0,fun _ ↦ by simp⟩
  · refine ⟨0,i.1.succ,fun j ↦ ?_⟩
    rw [signed]
    by_cases hi : i.1 = j <;> simp [hi,Ne.symm (Fin.succ_ne_zero j)]
  refine ⟨k.1.succ,i.1.succ,fun j ↦ ?_⟩
  rw [Pi.add_apply,Int.cast_add,signed,signed]
  by_cases hi : i.1 = j <;> by_cases hk : k.1 = j <;> simp [hi,hk,one]
  decide

theorem signedReduction : SignedReduction := by
  intro n m A simple root
  rw [space, d₂_dual, d₂, ← saturated (inverse A simple root).1]
  apply Binary.Regular.zero
  choose a b eq using fun e ↦ arc (simple e)
  let G : Digraph (m+1) n := ⟨a,b⟩
  let T := G.incidence.submatrix Fin.succ id
  have he : T.map (Int.castRingHom (ZMod 2)) = Aᵀ.map (Int.castRingHom (ZMod 2)) :=
    Matrix.ext fun j e ↦ eq e j
  exact ⟨m,T,(incidence_tu G).submatrix _ _,by rw [Binary.rowSpace,he]; rfl⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
