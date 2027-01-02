import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots
import GroupOptimization.DeltaModularIP.Shared.Terminal.Block

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem pinsImposeMarks_aux_dot [Fintype E] {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] (a : E → Dual (ZMod 2) W) (x : E → ZMod 2) (z : W) :
    Terminal.combination a x z = x ⬝ᵥ LinearMap.pi a z := by
  simp [Terminal.combination, LinearMap.sum_apply, dotProduct]

private theorem pinsImposeMarks_aux_sum [Fintype E] {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] (a : E → W) (x : E → ZMod 2) :
    Terminal.combination a x = ∑ e ∈ (support x).toFinset, a e := by
  simp only [Terminal.combination, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  rw [← Finset.sum_filter_of_ne (p := fun e ↦ x e ≠ 0) (by
    intro e _ h h0; exact h (by rw [h0, zero_smul]))]
  have eq : (Finset.univ.filter fun e ↦ x e ≠ 0) = (support x).toFinset := by
    ext; simp
  rw [eq]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (Set.mem_toFinset.mp he), one_smul]

private theorem pinsImposeMarks_aux_image [Fintype E] {D : Device E} (N : NormalForm D)
    (Q : Set E) :
    imposed N Q = ((Pair.onSet (LinearMap.ker (Terminal.combination N.σ)) Q).map
      (Terminal.combination N.α) : Set InputForm) := by
  ext j
  constructor
  · rintro ⟨Y, sub, zero, rfl⟩
    let x : E → ZMod 2 := (Y : Set E).indicator 1
    have supp : support x = ↑Y := by ext; simp [x]
    exact ⟨x, Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr (by
      rwa [pinsImposeMarks_aux_sum, supp, Finset.toFinset_coe]), supp.subset.trans sub⟩,
      by rw [pinsImposeMarks_aux_sum, supp, Finset.toFinset_coe]⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨zero, sub⟩ := Pair.mem_onSet.mp hx
  exact ⟨_, by simpa using sub, (pinsImposeMarks_aux_sum _ _).symm.trans
    (LinearMap.mem_ker.mp zero), (pinsImposeMarks_aux_sum _ _).symm⟩

private theorem pinsImposeMarks_aux_kernel [Fintype E] {D : Device E} (N : NormalForm D)
    (Q : Set E) (z : Input) :
    (fiber D Q z).Nonempty ↔ ∀ j ∈ imposed N Q, j z = 0 := by
  let a := LinearMap.pi N.α z
  let s := LinearMap.pi N.σ
  rw [pinsImposeMarks_aux_image]
  constructor
  · rintro ⟨x, hx, pins⟩ _ ⟨u, hu, rfl⟩
    obtain ⟨t, eq⟩ := (N.readings z x).mp hx
    obtain ⟨ker, sub⟩ := Pair.mem_onSet.mp hu
    have kill := DFunLike.congr_fun (LinearMap.mem_ker.mp ker) t
    rw [pinsImposeMarks_aux_dot] at kill ⊢
    have diff : u ⬝ᵥ (a + s t) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : u i = 0
      · rw [hi, zero_mul]
      change u i * (N.α i z + N.σ i t) = 0
      rw [← eq, pins i (sub hi), mul_zero]
    rw [dotProduct_add, show u ⬝ᵥ s t = 0 from kill, add_zero] at diff
    exact diff
  intro vanish
  have mem : Q.indicator a ∈ Block.keep (LinearMap.range s) Q := by
    rw [← Binary.dual_dual (Block.keep _ Q), Binary.mem_dual]
    intro v hv
    have ker : Q.indicator v ∈ LinearMap.ker (Terminal.combination N.σ) := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro t
      rw [pinsImposeMarks_aux_dot, dotProduct_comm]
      rw [Shared.Device.Words.dot]
      exact Binary.mem_dual.mp hv _
        (Shared.Wing.mem_keep_iff.mpr ⟨_, ⟨t, rfl⟩, rfl⟩)
    change v ⬝ᵥ Q.indicator (LinearMap.pi N.α z) = 0
    rw [Shared.Device.Words.dot, ← pinsImposeMarks_aux_dot]
    exact vanish _ ⟨_, Pair.mem_onSet.mpr ⟨ker, Set.support_indicator_subset⟩, rfl⟩
  obtain ⟨_, ⟨t, rfl⟩, eq⟩ := Shared.Wing.mem_keep_iff.mp mem
  refine ⟨a + s t, (N.readings _ _).mpr ⟨t, fun _ ↦ rfl⟩, fun i hi ↦ ?_⟩
  have val : s t i = a i := by simpa only [Set.indicator_of_mem hi] using congrFun eq i
  rw [Pi.add_apply, val, CharTwo.add_self_eq_zero]

/-- Claim B.M (Pins impose marks). After pinning Q, an input z is attainable
exactly when every form in Σ_Q vanishes on z. For the mark set J, Σ_Q ∩ J spans Σ_Q.
Every nonzero input part is a mark, and every mark is a sum of input parts.
Inputs agreeing on all marks have identical physical fibers for every pin set. -/
theorem pinsImposeMarks [Fintype E] (D : Device E) (N : NormalForm D) :
    (∀ Q, (∀ z, (fiber D Q z).Nonempty ↔ ∀ j ∈ imposed N Q, j z = 0) ∧
      imposed N Q = (Submodule.span (ZMod 2) (imposed N Q ∩ D.marks) : Set InputForm)) ∧
    (∀ e, N.α e ≠ 0 → N.α e ∈ D.marks) ∧
    (∀ j ∈ D.marks, ∃ Y : Finset E, ∑ e ∈ Y, N.α e = j) ∧
    ∀ z z', (∀ j ∈ D.marks, j z = j z') → ∀ Q, fiber D Q z = fiber D Q z' := by
  have mark (e) (hne : N.α e ≠ 0) : N.α e ∈ D.marks := by
    refine ⟨hne, insert e N.P, fun z ↦ ⟨fun zero ↦ ?_, ?_⟩⟩
    · refine ⟨fun i ↦ N.α i z, (N.readings _ _).mpr ⟨0, fun i ↦ by simp⟩, ?_⟩
      rintro i (rfl | hi)
      · exact zero
      change N.α i z = 0
      rw [show N.α i = 0 from N.inputZero ⟨i, hi⟩]; rfl
    rintro ⟨x, hx, pin⟩
    obtain ⟨t, eq⟩ := (N.readings z x).mp hx
    have val : t = 0 := by
      funext p
      have h := pin p (.inr p.property)
      rw [eq, N.inputZero p, LinearMap.zero_apply, zero_add, N.inverse] at h
      exact h
    simpa [eq, val] using pin e (.inl rfl)
  refine ⟨fun Q ↦ ⟨pinsImposeMarks_aux_kernel N Q, ?_⟩, mark, ?_, ?_⟩
  · let U := Pair.onSet (LinearMap.ker (Terminal.combination N.σ)) Q
    let g := Terminal.combination N.α
    let L := Submodule.span (ZMod 2) (imposed N Q ∩ D.marks)
    change imposed N Q = (L : Set InputForm)
    rw [pinsImposeMarks_aux_image]
    suffices U.map g = L from congrArg (fun A : Submodule (ZMod 2) InputForm ↦ (A : Set InputForm)) this
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      refine (Relations.span_elementary U).trans (Submodule.span_le.mpr ?_)
      intro x hx
      change g x ∈ L
      by_cases nz : g x = 0
      · rw [nz]; exact L.zero_mem
      refine Submodule.subset_span ⟨?_, nz, support x, fun z ↦ ?_⟩
      · rw [pinsImposeMarks_aux_image]
        exact ⟨x, hx.1, rfl⟩
      change g x z = 0 ↔ (fiber D (support x) z).Nonempty
      rw [pinsImposeMarks_aux_kernel, pinsImposeMarks_aux_image]
      constructor
      · rintro zero _ ⟨y, hy, rfl⟩
        obtain ⟨ker, sub⟩ := Pair.mem_onSet.mp hy
        by_cases ne : y = 0
        · rw [ne, map_zero]; rfl
        have mem : y ∈ U := Pair.mem_onSet.mpr
          ⟨ker, sub.trans (Pair.mem_onSet.mp hx.1).2⟩
        rw [Relations.bits_equal (Set.Subset.antisymm sub (hx.2.2 y mem ne sub))]
        exact zero
      exact fun all ↦ all _ ⟨x, Pair.mem_onSet.mpr
        ⟨(Pair.mem_onSet.mp hx.1).1, Set.Subset.rfl⟩, rfl⟩
    apply Submodule.span_le.mpr
    intro j hj
    exact (pinsImposeMarks_aux_image N Q) ▸ hj.1
  · rintro j ⟨ne, Q, hQ⟩
    have ker (z) : j z = 0 ↔ ∀ i ∈ imposed N Q, i z = 0 :=
      (hQ z).trans (pinsImposeMarks_aux_kernel N Q z)
    obtain ⟨z, nz⟩ : ∃ z, j z ≠ 0 := by
      by_contra! h
      exact ne (LinearMap.ext h)
    have h := mt (ker z).mpr nz
    push Not at h
    obtain ⟨i, ⟨Y, sub, kill, eq⟩, hit⟩ := h
    refine ⟨Y, eq.trans (LinearMap.ext fun w ↦ ?_)⟩
    by_cases zero : j w = 0
    · exact ((ker w).mp zero i (by
        exact ⟨Y, sub, kill, eq⟩)).trans zero.symm
    have same : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
    have test := (ker (w-z)).mp (by rw [map_sub, same _ _ zero nz, sub_self]) i
      (by exact ⟨Y, sub, kill, eq⟩)
    rw [map_sub, sub_eq_zero] at test
    exact test.trans (same _ _ hit zero)
  intro z z' agree Q
  have eq (e) : N.α e z = N.α e z' := by
    by_cases h : N.α e = 0
    · rw [h]; rfl
    exact agree _ (mark _ h)
  ext x
  simp only [fiber, Set.mem_ofPred_eq, N.readings, eq]

end GroupOptimization.DeltaModularIP.Reduction
end
