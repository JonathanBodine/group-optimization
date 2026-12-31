import GeneralDeltaChallenges.RepairCopies
import GeneralDeltaIP.RepairBasics.Results

/-! # Reading the second copy of a mark after a parity cut -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Function
open scoped Classical

/-- A constant discrepancy of two columns becomes a multiple of the parity
coordinate throughout the row space. -/
theorem parityRead : ParityRead := by
  intro I _ f S p one e a c diff x hx
  let ev := fun k ↦ (LinearMap.proj k : Bits I →ₗ[ZMod 2] ZMod 2)
  let L := ev e - (ev a + c • ev p)
  have sub : rows f S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    change f i e - (f i a + c * f i p) = 0
    rw [one i hi, mul_one, diff i hi, sub_self]
  obtain ⟨mem, zero⟩ := mem_cut.mp hx
  have eq : x e - (x a + c * x p) = 0 := LinearMap.mem_ker.mp (sub mem)
  simpa only [zero p rfl, mul_zero, add_zero] using sub_eq_zero.mp eq

/-- A distinct error position for each row becomes a copy of its identity
coordinate. All remaining marked positions are constant across the rows. -/
theorem copies_of_errors {I : Type} [Fintype I] {U : Space I} {O D S A : Set I}
    {f : I → Bits I} {p : I} {g : I → I} {y : Bits I} (idn : IdentityRows U D f)
    (sd : S ⊆ D) (do' : D ⊆ O) (a : A ⊆ O \ D) (hp : p ∈ A)
    (one : ∀ i ∈ S, f i p = 1) (same : manyEqual f S A) (inj : Set.InjOn g S)
    (err : ∀ i ∈ S, support (f i - y) ∩ ((O \ D) \ A) = {g i}) :
    Doubled f O D S p g := by
  have hit (i) (hi : i ∈ S) : f i (g i) - y (g i) ≠ 0 ∧ g i ∈ (O \ D) \ A := by
    have h : g i ∈ support (f i - y) ∩ ((O \ D) \ A) := by rw [err i hi]; exact rfl
    exact h
  have exactAt (i) (hi : i ∈ S) (e) (he : e ∈ (O \ D) \ A) (ne : e ≠ g i) :
      f i e = y e := by
    apply sub_eq_zero.mp
    by_contra nz
    have h : e ∈ support (f i - y) ∩ ((O \ D) \ A) := ⟨nz, he⟩
    rw [err i hi] at h
    exact ne h
  refine ⟨sd, do', (a hp).1, one, fun i hi ↦ (hit i hi).2.1, inj, ?_, ?_⟩
  · intro x hx i hi
    refine parityRead f S p one (g i) i (y (g i)) ?_ x hx
    intro j hj
    rw [(idn.2 j (sd hj)).2 i (sd hi)]
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact sub_eq_iff_eq_add.mp ((by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (hit i hi).1)
    rw [ite_eq_right eq, zero_add]
    exact exactAt j hj _ (hit i hi).2 (fun sameG ↦ eq (inj hi hj sameG))
  intro x hx e he
  have constant : ∃ c, ∀ i ∈ S, f i e = c := by
    by_cases hd : e ∈ D
    · refine ⟨0, fun i hi ↦ ?_⟩
      have ne : e ≠ i := fun eq ↦ he.2 (.inl (eq.symm ▸ hi))
      exact ((idn.2 i (sd hi)).2 e hd).trans (ite_eq_right ne)
    by_cases ha : e ∈ A
    · by_cases live : S.Nonempty
      · obtain ⟨j, hj⟩ := live
        exact ⟨f j e, fun i hi ↦ same i hi j hj e ha⟩
      exact ⟨0, fun i hi ↦ (live ⟨i, hi⟩).elim⟩
    exact ⟨y e, fun i hi ↦ exactAt i hi e ⟨⟨he.1, hd⟩, ha⟩
      (fun eq ↦ he.2 (.inr ⟨i, hi, eq.symm⟩))⟩
  obtain ⟨c, value⟩ := constant
  refine (parityRead f S p one e p (c - 1) ?_ x hx).trans ((mem_cut.mp hx).2 p rfl)
  intro i hi
  rw [value i hi, one i hi, add_sub_cancel]

end GroupOptimization.GeneralDeltaIP.PairRepair
