import GeneralDeltaChallenges.Paper3Compression
import GeneralDeltaIP.DeviceFeed.Results
import GeneralDeltaIP.DeviceExtract.Results
import GeneralDeltaIP.DeviceRestore.Results
import GeneralDeltaIP.Width.Minor

/-!
# Two-input compression with the original device labels

The normalization lemma in the original library splits two-mark devices.
We retain the original device index as the first component of each new
label. Hence the local estimates can be read on the original devices.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Device Replication Function GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
  {t : E → C} {s : M → C} {Y U : Space E} {V : Space M}
  {f : Bits E →ₗ[ZMod 2] Bits M}

omit [Fintype E] [Fintype M] in
theorem CompressionOn.raw (h : CompressionOn t U V) : Compression U V := by
  obtain ⟨I, inst, u, R, s, g, h⟩ := h
  exact ⟨I, C, inst, inferInstance, t, u, R, s, g, h⟩

theorem split_refining (h : Listed t s Y f) :
    ∃ t' : E → C × Option M, (∀ i, (t' i).1 = t i) ∧ Frame t' (Device.split s) Y f := by
  obtain ⟨a, ha⟩ := colourWords _ _ _ _ h
  let t' (i : E) := (t i, (a i).2)
  have col : Colour (Device.split s) Y f t' := by
    intro x hx
    obtain ⟨i, hi⟩ := hx.one_cell (Colour.independent h)
    obtain ⟨⟨k, hk⟩, hread⟩ := ha x hx
    refine ⟨⟨(i,k.2), fun j hj ↦ Prod.ext (hi hj) (show (a j).2 = k.2 from congrArg Prod.snd
      (show a j = k from hk hj))⟩, ?_⟩
    rcases hread with off | ⟨j, hj, sub⟩
    · exact .inl off
    obtain ⟨y, hy, ne⟩ := h.live j
    rcases h.account i x hx hi with off | ⟨l, hl, read⟩
    · exact (ne ((hj _ hy).symm.trans (off _ hy))).elim
    have eq : l = j := h.same fun y hy ↦ (read y hy).symm.trans (hj y hy)
    subst l
    refine .inr ⟨j,hj,fun e he ↦ Prod.ext ?_ ?_⟩
    · exact (show t e = i from hi he).trans (show s j = i from hl).symm
    exact show (a e).2 = (Device.split s j).2 from congrArg Prod.snd (show a e = Device.split s j from sub he)
  obtain ⟨ind, shape⟩ := splitImage _ _ _ _ h
  obtain ⟨blocks, act⟩ := colourBlocks _ _ _ _ col ind
  refine ⟨t', fun _ ↦ rfl, blocks, act, shape, h.live, fun _ _ _ ↦ h.same, ?_⟩
  intro j
  obtain ⟨x, hx, _, read⟩ := h.witness j
  refine ⟨support x, ?_, exposeWord _ _ _ _ hx read⟩
  rcases (col x hx).2 with off | ⟨i, other, sub⟩
  · obtain ⟨y, hy, ne⟩ := h.live j
    exact absurd ((read _ hy).symm.trans (off _ hy)) ne
  have eq : i = j := h.same fun y hy ↦ (other y hy).symm.trans (read y hy)
  exact eq ▸ sub

theorem CompressionOn.frame (h : CompressionOn t U V) :
    ∃ (t' : E → C × Option M) (s' : M → C × Option M) (Y : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M),
      (∀ i, (t' i).1 = t i) ∧ Frame t' s' Y f ∧ Realizes Y f U ∧ U.map f = V := by
  obtain ⟨I, _, u, R, s, g, inputs, L, le, rfl⟩ := h
  obtain ⟨f, list, eq, ker⟩ := inputList _ _ _ _ _ inputs L
  obtain ⟨t', ht, fr⟩ := split_refining list
  refine ⟨t', Device.split s, _, f, ht, fr, realizes_feed _ ker, ?_⟩
  rw [inputs.map_feed _ eq, Submodule.map_comap_eq, inf_eq_right.mpr le]

theorem projection_bounds (U : Space E) {S T : Set E} (h : S ⊆ T) :
    regularDistance (project U S) ≤ regularDistance (project U T) ∧
    branchWidth (project U S) ≤ branchWidth (project U T) := by
  let A := (Subtype.val : T → E) ⁻¹' S
  let e : S ≃ A := ⟨fun i ↦ ⟨⟨i.val, h i.property⟩, i.property⟩,
    fun i ↦ ⟨i.val.val, i.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have eq : project U S = copies (project (project U T) A) e := by
    rw [copies, project, project, project, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [eq]
  exact ⟨(regularDistance_copies_le e _).trans (regularDistance_project_le _ A),
    (branchWidth_copies_le e _).trans (branchWidth_project_le _ A)⟩

theorem compressionBound : CompressionBound := by
  intro k a d
  obtain ⟨b, hb⟩ := restore k a d
  refine ⟨b, ?_⟩
  intro E M C _ _ _ t U V h
  obtain ⟨t', s', Y, f, ht, hf, hu, rfl⟩ := h.frame
  refine ⟨compressionFlags _ _ _ _ hf U hu, ?_⟩
  intro hk ha hd
  apply hb _ _ _ _ hf U hu hk ha
  intro c
  have sub : t' ⁻¹' {c} ⊆ t ⁻¹' {c.1} := by
    intro i hi
    exact (ht i).symm.trans (congrArg Prod.fst (show t' i = c from hi))
  exact (projection_bounds U sub).1.trans (hd _)

end GroupOptimization.GeneralDeltaIP.Paper.S3
