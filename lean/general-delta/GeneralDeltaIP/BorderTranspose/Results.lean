import GeneralDeltaChallenges.BorderChart

/-! # Transposing a chart with silent boundary responses -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Function Matrix
open scoped Classical

theorem pickValid : PickValid := by
  intro R C S T I J A p q good ip iq K L _ _ u v iu iv
  exact good (p ∘ u) (q ∘ v) (ip.comp iu) (iq.comp iv)

variable {R C S T : Type} [Fintype R] [Fintype C]

private theorem onto_eval {f : R → Bits C} (sq : Fintype.card R = Fintype.card C)
    (det : detects f) : Surjective (evaluate f) := by
  have inj : Injective (evaluate f) := by
    intro x y same
    apply sub_eq_zero.mp
    apply det
    change (x-y) ᵥ* of f = 0
    rw [sub_vecMul]
    exact sub_eq_zero.mpr same
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [Bits,sq]⟩).2

private theorem pair_eval (A : Chart R C S T) (x : Bits R) (y : Bits C) :
    evaluate A.entry x ⬝ᵥ y = x ⬝ᵥ evaluate (transposeChart A).entry y := by
  change (x ᵥ* of A.entry) ⬝ᵥ y = _
  rw [← dotProduct_mulVec]
  exact congrArg (x ⬝ᵥ ·) (funext fun i ↦ dotProduct_comm (A.entry i) y)

/-- Pair each original silent solution with a solution of the transpose.
The same scalar tests the feed on one side and the output on the other. -/
theorem transposeObstruction : TransposeObstruction := by
  rintro R C S T _ _ A ⟨live,sq,det,quiet⟩
  have dual : detects (transposeChart A).entry := by
    intro y zero
    apply dotProduct_eq_zero
    intro z
    obtain ⟨x,rfl⟩ := onto_eval sq det z
    rw [dotProduct_comm,pair_eval,zero,dotProduct_zero]
  refine ⟨(Fintype.card_pos_iff.mp (sq ▸ Fintype.card_pos)),sq.symm,dual,?_⟩
  intro s
  obtain ⟨y,eq⟩ := onto_eval sq.symm dual (fun i ↦ A.out i s)
  refine ⟨y,eq,?_⟩
  funext t
  obtain ⟨x,feed,zero⟩ := quiet t
  change y ⬝ᵥ (fun j ↦ A.feed j t) = 0
  rw [← feed,dotProduct_comm,pair_eval,eq]
  exact congrFun zero s

theorem transposeValid : TransposeValid := by
  intro R C S T A good I J _ _ p q ip iq bad
  exact good q p iq ip (transposeObstruction _ bad)

end GroupOptimization.GeneralDeltaIP.Border
