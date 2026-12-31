import GeneralDeltaChallenges.RepairPotential
import GeneralDeltaIP.RepairCoeffs.Results
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Testing coefficient spaces via pinned potentials -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Binary Relations Block Replication Function
open scoped Classical

theorem coeffImage : CoeffImage := by
  intro E M _ _ T S D
  let H := (Sum.inl : E → E ⊕ M) '' Sᶜ ∪ Sum.inl '' D
  have off (i : M) : Sum.inr i ∉ H := by simp [H]
  have eq : (H ∪ Set.range (Sum.inr : M → E ⊕ M))ᶜ = Sum.inl '' (S \ D) := by
    ext i
    cases i <;> simp [H]
  rw [attainable, coeff, ← cut_union]
  change dual (copies (center (dual T) H) Sum.inr) = _
  rw [Mark.PanelDuality.dual_copies Sum.inr_injective off, dual_dual, eq]
  rfl

theorem coeffTest_of_product (h : GeneratedDual) : CoeffTest := by
  intro E M _ _ T S
  constructor
  · intro gen D sub
    have mult := (h _).mp (gen (S \ D))
    rwa [coeffImage, Set.sdiff_sdiff_cancel_left sub] at mult
  intro mult D
  apply (h _).mpr
  rw [coeffImage]
  exact mult _ Set.sdiff_subset

theorem edgeSide_spec : EdgeSide := by
  intro E M J _ _ _ a b p S T
  have value (x : Bits J) (e : E) (he : e ∈ S) :
      edgeRead a b p S x (.inl e) = x (a e) + x (b e) := by
    simp [edgeRead, he]
  have zero (x : Bits J) (e : E) (he : e ∉ S) :
      edgeRead a b p S x (.inl e) = 0 := by
    simp [edgeRead, he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ e hit
    exact by_contra fun off ↦ hit (zero x e off)
  · refine ⟨1, ?_⟩
    funext i
    cases i with
    | inr _ => rfl
    | inl e =>
      by_cases he : e ∈ S
      · rw [value _ _ he]
        exact CharTwo.add_self_eq_zero _
      exact zero _ _ he
  · intro inj
    apply top_unique
    intro y _
    exact ⟨_, ⟨extend p y 0, rfl⟩, funext fun i ↦ inj.extend_apply y 0 i⟩
  intro D sub
  have equal (x : Bits J) (hx : edgeRead a b p S x ∈ center T (Sum.inl '' D))
      (e : E) (he : e ∈ D) : x (a e) = x (b e) := by
    have z := (mem_cut.mp hx).2 _ ⟨e, he, rfl⟩
    rw [value _ _ (sub he)] at z
    exact add_right_cancel (z.trans (CharTwo.add_self_eq_zero (x (b e))).symm)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨u, rfl⟩ := (mem_cut.mp hx).1
  obtain ⟨v, rfl⟩ := (mem_cut.mp hy).1
  refine ⟨edgeRead a b p S (u*v), mem_cut.mpr ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
  rintro _ ⟨e, he, rfl⟩
  rw [value _ _ (sub he), Pi.mul_apply, Pi.mul_apply, equal u hx e he, equal v hy e he,
    CharTwo.add_self_eq_zero]

theorem edgePairs_of_test (h : CoeffTest) : EdgePairs := by
  intro E M J _ _ _ a b p S
  obtain ⟨_, shift, _, mult⟩ := edgeSide_spec a b p S
  exact ⟨(coeffBasics _ S).2.1 shift, (h _ S).mpr mult⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
