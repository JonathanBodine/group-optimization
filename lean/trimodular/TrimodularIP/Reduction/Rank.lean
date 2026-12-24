import TrimodularIP.Reduction.SmallMatrix
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity

/-!
# Full column rank and the determinant promise used by Paper II
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

variable {A : Mat ℤ m n} {M : Mat ℤ m n} {Δ : ℕ}

theorem full_of_rank (hr : (overQ A).rank = n) : Full A :=
  Certificates.fullOfRank hr

theorem rank_of_full (hf : Full A) : (overQ A).rank = n := by
  have hi : Function.Injective (overQ A).mulVecLin :=
    Matrix.mulVec_injective_iff.mpr ((Distance.integer_independent ℚ A).mpr hf)
  have he := (overQ A).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hi,finrank_bot,add_zero,Module.finrank_pi,
    Fintype.card_fin] at he
  exact he

theorem minors_of_rank (h : RankMinors A 3) (hr : (overQ A).rank = n) :
    ∀ f, |orderedDet A f| ≤ 3 := by
  intro f
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show (orderedDet A f).natAbs ≤ 3 from h _ hr.symm _ id)

theorem rank_minors (hf : Full M) (h : ∀ f, |orderedDet M f| ≤ 3) :
    RankMinors M 3 := by
  intro r hr
  have hr' := hr.trans (rank_of_full hf)
  clear hr
  subst r
  intro f g
  by_cases hg : Function.Injective g
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have he : (M.submatrix f g).det = (σ.sign : ℤ) * orderedDet M f := by
      exact Matrix.det_permute' σ (M.submatrix f id)
    have hh := h f
    rw [← Int.ofNat_le,Int.natCast_natAbs,he,abs_mul]
    rcases Int.units_eq_one_or σ.sign with e|e <;> simpa [e] using hh
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hg
    rw [Matrix.det_zero_of_column_eq hne (fun k ↦ by simp [hij])]
    decide

theorem normalize_input (h : RankMinors A 3) (hr : (overQ A).rank = n) :
    ∃ U : Mat ℤ n n, IsUnit U.det ∧ Full (A * U) ∧
      (∀ f, |orderedDet (A * U) f| ≤ 3) ∧
      (∀ i j, |(A * U) i j| ≤ 3) ∧ HasBlock (A * U) := by
  have hh := minors_of_rank h hr
  have hm : FullMinorBound (realMat A) 3 := by
    intro f
    rw [← cast_orderedDet]
    exact_mod_cast hh f
  obtain ⟨U,hU,hf,hd,he,hb⟩ := reduceEntriesWithBlock hm (full_of_rank hr)
  exact ⟨U,hU,hf,fun f ↦ (hd f).trans_le (hh f),he,hb⟩

end GroupOptimization.TrimodularIP.Short
