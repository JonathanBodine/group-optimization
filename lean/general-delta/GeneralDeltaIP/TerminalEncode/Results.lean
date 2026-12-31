import GeneralDeltaIP.TerminalEncode.Columns
import GeneralDeltaIP.TerminalColumns.Basic
import GeneralDeltaIP.PairGeneration.Results

/-! # Transferring pair generation to every column trace

The trace on any column subset consists precisely of the readings of
relation words supported on the corresponding labels. Elementary words
of this restriction generate the trace by readings of weight at most two.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Function Relations
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {E M : Type} [Fintype E]
    {A : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {Q : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {m : Bits E →ₗ[ZMod 2] K}

theorem Encodes.trace (enc : Encodes A f Q t m) (S : Set E) :
    (lin ((fun e ↦ m (Pi.single e 1)) '' S) ⊓ Q).map t = (Pair.onSet A S).map f := by
  rw [lin_columns]
  ext z
  constructor
  · rintro ⟨u,⟨⟨x,hx,rfl⟩,mem⟩,rfl⟩
    have ha := (enc.mem x).mp mem
    exact ⟨x,Pair.mem_onSet.mpr ⟨ha,mem_only.mp hx⟩,(enc.read _ ha).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨ha,sub⟩ := Pair.mem_onSet.mp hx
  exact ⟨m x,⟨⟨x,mem_only.mpr sub,rfl⟩,(enc.mem _).mpr ha⟩,enc.read _ ha⟩

theorem traceTransfer : TraceTransfer := by
  intro K _ _ _ E M _ _ A f Q t m enc pair X sub
  let col : E → K := fun e ↦ m (Pi.single e 1)
  let S := col ⁻¹' X
  have eq : col '' S = X := Set.image_preimage_eq_of_subset sub
  rw [← eq,enc.trace]
  unfold Generated
  apply Submodule.map_le_iff_le_comap.mpr
  refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
  intro x hx
  have small := (pair.onSet S).2 x hx
  rw [Nat.card_coe_set_eq] at small
  exact Submodule.subset_span ⟨⟨x,hx.1,rfl⟩,small⟩

end GroupOptimization.GeneralDeltaIP.Terminal
