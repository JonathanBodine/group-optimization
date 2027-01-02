import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitConsecutiveJumpHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42, Step 4(b) (Cluster type). On all consecutive pairs of a given
cluster, M⁰ always agrees with Ā⁰ or always agrees with Ā¹. -/
theorem limitClusterType {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P : Fin p) :
    (∀ i j : ℤ, i = j ∨ i = j + 1 → D.M false (P, i) (P, j) = D.A.A₀ (P, i) (P, j)) ∨
    (∀ i j : ℤ, i = j ∨ i = j + 1 → D.M false (P, i) (P, j) = D.A.A₁ (P, i) (P, j)) := by
  have ord : Shared.Cross.ordered (limitConsecutiveJump_aux_pattern D) :=
    limitConsecutiveJump_aux_order D _rec
  have line := limitConsecutiveJump_aux_line D _rec P
  obtain ⟨b,hb⟩ := Shared.Cross.firstAlong _ ord _ _ line
  have test (i j : ℤ) (h : i = j ∨ i = j+1) :
      D.M false (P,i) (P,j) = if false = b then D.A.A₀ (P,i) (P,j) else D.A.A₁ (P,i) (P,j) := by
    have e := ((Shared.Cross.read _ ord (P,i) (P,j)).2 ((line i j).mpr h)).2 false
    rw [hb i j h,limitConsecutiveJump_aux_inner] at e
    exact e
  cases b
  · exact .inl test
  · exact .inr test

end GroupOptimization.DeltaModularIP
end
