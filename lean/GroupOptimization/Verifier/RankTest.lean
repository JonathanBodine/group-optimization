import GroupOptimization.Verifier.Tuples
import GroupOptimization.Verifier.Displays
import GroupOptimization.Verifier.DisplayCases

/-!
# A fixed-rank test for the matrix displays

Enumerate the two tuples of each square minor up to order five. Test
the rank independently, so larger minors are forced to vanish.
-/

namespace GroupOptimization

open Polyhedra StarRefinement Matrix
open scoped Classical

namespace Verifier

variable {r e : ℕ} {A : Mat ℤ r e}

def MinorTest (A : Mat ℤ r e) (k : ℕ) : Prop :=
  ∀ (I : Fin k → Fin r) (J : Fin k → Fin e),
    |((A.map (Int.castRingHom ℚ)).submatrix I J).det| ≤ 1

theorem minor_test_iff {k : ℕ} (I : Fin k → Fin r) (J : Fin k → Fin e) :
    |((A.map (Int.castRingHom ℚ)).submatrix I J).det| ≤ 1 ↔
      (A.submatrix I J).det ∈ Set.range SignType.cast := by
  have h : ((A.submatrix I J).det : ℚ) = ((A.submatrix I J).map (Int.castRingHom ℚ)).det :=
    (Int.castRingHom ℚ).map_det (A.submatrix I J)
  rw [sign_iff_abs_le]
  change |((A.submatrix I J).map (Int.castRingHom ℚ)).det| ≤ 1 ↔ _
  rw [← h]
  norm_cast

theorem rank_test (K : ℕ) :
    ((A.map (Int.castRingHom ℚ)).rank ≤ K ∧ ∀ k ≤ K, MinorTest A k) ↔
      ((A.map (Int.castRingHom ℚ)).rank ≤ K ∧ TotallyUnimodular A) := by
  rw [TotallyUnimodular, isTotallyUnimodular_iff]
  refine ⟨fun ⟨hr,ht⟩ ↦ ⟨hr,?_⟩, fun ⟨hr,ht⟩ ↦
    ⟨hr,fun k _ I J ↦ (minor_test_iff I J).mpr (ht _ _ _)⟩⟩
  intro k I J
  apply (minor_test_iff ..).mp
  by_cases hk : k ≤ K
  · exact ht k hk I J
  have hz : ((A.map (Int.castRingHom ℚ)).submatrix I J).det = 0 := by
    by_contra he
    have h := (rank_submatrix_le (A.map (Int.castRingHom ℚ)) I J).trans hr
    rw [rank_of_det_ne_zero he, Fintype.card_fin] at h
    contradiction
  rw [hz]
  simp

end Verifier

namespace GroupSFM.Machine.Run

open Verifier

variable {Ω : Type*} {E : Env Ω} {r e : Ω → ℕ} {A : ∀ u, Mat ℤ (r u) (e u)}

theorem minorTest (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (he : SP E (fun u ↦ .idx (e u))) (k : ℕ) :
    SP E (fun u ↦ .bit (decide (MinorTest (A u) k))) := by
  let Q (u : Ω) (I : Fin k → Fin (r u)) (J : Fin k → Fin (e u)) :=
    |(((A u).map (Int.castRingHom ℚ)).submatrix I J).det| ≤ 1
  refine (ha.len.allIndices k (fun u I ↦ ∀ J, Q u I J) ?_).iff fun _ ↦ Iff.rfl
  intro U j D l I hi
  refine (he.pull l).allIndices k (fun i ↦ Q (j i) (I i)) ?_
  intro V f B m J hj
  have hd := (((ha.pull l).pickRows hi).pull m).pickColumns hj
  exact hd.determinant.absQ.leQ (oneQ B)

theorem smallMinors (ha : SP E (fun u ↦ .mat ((A u).map Int.cast)))
    (he : SP E (fun u ↦ .idx (e u))) (K : ℕ) :
    SP E (fun u ↦ .bit (decide (∀ k ≤ K, MinorTest (A u) k))) := by
  induction K with
  | zero =>
    exact (ha.minorTest he 0).iff fun _ ↦ by simp
  | succ K ih =>
    refine (ih.conj (ha.minorTest he (K+1))).iff fun u ↦ ⟨?_,?_⟩
    · rintro ⟨h,ht⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hl
      · exact ht
      exact h _ (Nat.le_of_lt_succ hl)
    exact fun h ↦ ⟨fun _ hk ↦ h _ (Nat.le_succ_of_le hk), h _ le_rfl⟩

theorem smallDisplay {d : ∀ u, Display (e u)}
    (hd : SP E (fun u ↦ .signedDisplay (d u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .bit (decide (Verifier.Small (d u)))) := by
  refine hd.byDisplay (fun _ t ↦ .bit (decide (Verifier.Small t))) ?_ ?_ ?_
  · intro _ _ _ D _ _ _
    exact (yes D).holds.iff fun _ ↦ iff_of_true rfl trivial
  · intro _ _ _ D _ _ _
    exact (yes D).holds.iff fun _ ↦ iff_of_true rfl trivial
  intro U j p D l M hm
  exact ((hm.matrixRank.le (const D 5)).conj (hm.smallMinors (he.pull l) 5)).iff
    fun _ ↦ rank_test 5

end GroupSFM.Machine.Run
end GroupOptimization
