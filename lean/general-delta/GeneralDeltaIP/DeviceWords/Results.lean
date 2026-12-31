import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.PairGeneration.Results

/-! # Exposed marks are read by elementary equations in their own block -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Words

variable {P : Set E} {j : M} {x y : Bits E}

/-- If all supported elementary equations vanish on a physical word, its
marks have a representative vanishing at the proposed pins. -/
theorem lift (hy : y ∈ Y)
    (zero : ∀ x, Pair.Elementary (Pair.onSet (equations Y f) P) x → x ⬝ᵥ y = 0) :
    f y ∈ (center Y P).map f := by
  let W := Y ⊓ LinearMap.ker f
  have orth : Pair.onSet (equations Y f) P ≤
      LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) y) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr fun x hx ↦ ?_)
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm,zero x hx]
  have mem : P.indicator y ∈ Block.keep W P := by
    rw [← dual_dual (Block.keep W P),mem_dual]
    intro v hv
    have d : P.indicator v ∈ equations Y f := by
      refine mem_dual.mpr fun z hz ↦ ?_
      rw [dot]
      exact mem_dual.mp hv _ (Wing.mem_keep_iff.mpr ⟨z,hz,rfl⟩)
    rw [dot,dotProduct_comm]
    exact orth (Pair.mem_onSet.mpr ⟨d,Set.support_indicator_subset⟩)
  obtain ⟨z,hz,eq⟩ := Wing.mem_keep_iff.mp mem
  refine ⟨y-z,Wing.mem_center_iff.mpr ⟨Y.sub_mem hy hz.1,?_⟩,?_⟩
  · intro i hi
    exact sub_eq_zero.mpr (by simpa [hi] using congrFun eq.symm i)
  rw [map_sub,LinearMap.mem_ker.mp hz.2,sub_zero]

/-- The physical pins realize exactly one mark pin. Hence every equation
on these pins annihilates words on which that mark is zero. -/
theorem vanishes (expose : (center Y P).map f = center (Y.map f) {j})
    (hx : x ∈ Pair.onSet (equations Y f) P) (hy : y ∈ Y) (off : f y j = 0) :
    x ⬝ᵥ y = 0 := by
  have mem : f y ∈ (center Y P).map f := by
    rw [expose]
    exact Wing.mem_center_iff.mpr ⟨⟨y,hy,rfl⟩,by simpa using off⟩
  obtain ⟨z,hz,eq⟩ := mem
  obtain ⟨dualX,sub⟩ := Pair.mem_onSet.mp hx
  have diff : y-z ∈ Y ⊓ LinearMap.ker f :=
    ⟨Y.sub_mem hy hz.1,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  have zero : x ⬝ᵥ z = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · rw [hi,zero_mul]
    rw [(Wing.mem_center_iff.mp hz).2 i (sub hi),mul_zero]
  have h := mem_dual.mp dualX _ diff
  rwa [dotProduct_comm, dotProduct_sub,zero,sub_zero] at h

end Words

theorem markWords : MarkWords := by
  intro E M C _ _ _ t s Y f fr j
  obtain ⟨P,sub,expose⟩ := fr.expose j
  obtain ⟨y,hy,live⟩ := fr.live j
  have existsWord : ∃ x, Pair.Elementary (Pair.onSet (equations Y f) P) x ∧ x ⬝ᵥ y ≠ 0 := by
    by_contra! zero
    have mem := Words.lift (P := P) (f := f) hy zero
    rw [expose] at mem
    exact live ((Wing.mem_center_iff.mp mem).2 _ rfl)
  obtain ⟨x,hx,hit⟩ := existsWord
  refine ⟨x,Pair.elementary_of_onSet hx,(Pair.mem_onSet.mp hx.1).2.trans sub,?_⟩
  intro z hz
  by_cases off : f z j = 0
  · exact (Words.vanishes expose hx.1 hz off).trans off.symm
  have eq := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ off live
  have h := Words.vanishes expose hx.1 (Y.sub_mem hz hy)
    (by rw [map_sub,Pi.sub_apply,eq,sub_self])
  rw [dotProduct_sub,sub_eq_zero] at h
  exact h.trans ((by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hit off)

end GroupOptimization.GeneralDeltaIP.Device
