import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.10), fibers of the minor in Theorem 6.11(1). In the case
with at most three survivors per device, a surviving word is exactly the
restriction on K₀ and a choice from each surviving fiber F'ᵢ(yᵢ) for a
compressed word vanishing on Q₀ with yᵢ ∈ mᵢ(Aᵢ). -/
theorem minorFibers [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (Q K : Set E)
    (apart : Disjoint Q K) (connected : InternallyFourConnected (proj (cleared V Q) K))
    (large : 7 ≤ K.ncard) (few : ∀ i, (K ∩ deviceSet D i).ncard ≤ 3) :
    ∀ r, r ∈ proj (cleared V Q) K ↔ ∃ y ∈ Vbar,
      (∀ e : {e // D.tag e = none}, e.val ∈ Q → y (D.coord (.inl e)) = 0) ∧
      (∀ (e : {e // D.tag e = none}) (h : e.val ∈ K), r ⟨e.val, h⟩ = y (D.coord (.inl e))) ∧
      ∀ i, DeviceFiber D Q K i y r := by
  clear apart connected large few
  intro r
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨mem, pins⟩ := Shared.Wing.mem_center_iff.mp hx
    obtain ⟨y, hy, base, parts⟩ := (compression.2 _).mp mem
    refine ⟨y, hy, fun e he ↦ (base e).trans (pins _ he), fun e _ ↦ (base e).symm, ?_⟩
    intro i
    obtain ⟨z, hz, val⟩ := parts i
    exact ⟨z, val, _, ⟨hz, fun e h ↦ pins e h⟩, fun _ _ ↦ rfl⟩
  rintro ⟨y, hy, pins, base, parts⟩
  unfold DeviceFiber at parts
  choose z val x hx readout using parts
  have pick (e : E) : ∃ a : ZMod 2,
      (∀ h : D.tag e = none, y (D.coord (.inl ⟨e, h⟩)) = a) ∧
      (∀ i (h : D.tag e = some i), x i ⟨e, h⟩ = a) ∧
      (e ∈ Q → a = 0) ∧ ∀ h : e ∈ K, a = r ⟨e, h⟩ := by
    rcases (show D.tag e = none ∨ ∃ i, D.tag e = some i by cases D.tag e <;> simp) with tag | ⟨i, tag⟩
    · refine ⟨y (D.coord (.inl ⟨e, tag⟩)), fun _ ↦ rfl, fun _ h ↦ (by cases tag.symm.trans h),
        pins ⟨e, tag⟩, fun h ↦ (base ⟨e, tag⟩ h).symm⟩
    · refine ⟨x i ⟨e, tag⟩, fun h ↦ (by cases tag.symm.trans h), ?_,
        fun h ↦ (hx i).2 ⟨e, tag⟩ h, fun h ↦ (readout i ⟨e, tag⟩ h).symm⟩
      intro j h
      cases Option.some.inj (tag.symm.trans h)
      rfl
  choose w old new vanish keep using pick
  refine ⟨w, Shared.Wing.mem_center_iff.mpr ⟨(compression.2 w).mpr ?_, vanish⟩,
    funext fun e ↦ keep _ e.property⟩
  refine ⟨y, hy, fun e ↦ old _ e.property, fun i ↦ ⟨z i, ?_, val i⟩⟩
  rw [show (fun e : {e // D.tag e = some i} ↦ w e.val) = x i from
    funext fun e ↦ (new _ i e.property).symm]
  exact (hx i).1

end GroupOptimization.DeltaModularIP.Reduction
end
