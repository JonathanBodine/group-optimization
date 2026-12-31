import GeneralDeltaIP.DeviceExtract.Combine
import GeneralDeltaIP.DeviceExtract.Local
import GeneralDeltaIP.DeviceStarSlots.Results
import GeneralDeltaIP.DeviceWords.Results
import GeneralDeltaIP.DeviceRead.Results

/-! # Compressing all two-input relations does not increase the flag count -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

theorem choosePositions : ChoosePositions := by
  intro E M C _ _ _ t s Y f fr c
  obtain ⟨tag,ind,part,within,contained⟩ := componentTags t s Y f fr
  choose x elem inside reads using markWords t s Y f fr
  have has (j : M) : ∃ i, x j i ≠ 0 := Function.ne_iff.mp (elem j).2.1
  choose e he using has
  let h (i : M) := tag (e i)
  have group (j : M) : support (x j) ⊆ tag ⁻¹' {h j} := contained _ (elem j) _ (he j)
  by_cases sep : Set.InjOn h (s ⁻¹' {c})
  · apply Positions.direct
    refine separateSlots Y f (t ⁻¹' {c}) Subtype.val tag (x ∘ Subtype.val) (h ∘ Subtype.val)
      ind (fun i j eq ↦ Subtype.ext (sep i.property j.property eq)) ?_
    intro j
    have sub : support (x j.val) ⊆ t ⁻¹' {c} := by
      have eq : s j.val = c := j.property
      exact fun _ h ↦ Eq.trans (inside _ h) eq
    exact ⟨elem _,reads _,Set.subset_inter sub (group _)⟩
  unfold Set.InjOn at sep
  push Not at sep
  obtain ⟨i,hi,j,hj,eq,ne⟩ := sep
  rcases fr.shape c with sub|⟨a,inj,full,ev⟩
  · exact (ne (sub hi hj)).elim
  have even : ∀ y ∈ Y, parity a (f y) = 0 := fun y hy ↦ ev _ ⟨y,hy,rfl⟩
  let B := tag ⁻¹' {h i}
  have sub : B ⊆ t ⁻¹' {c} := by
    have eq₀ : t (e i) = s i := inside i (he i)
    have eq₁ : s i = c := hi
    rw [← eq₁,← eq₀]
    exact within _
  have ai : i ∈ Set.range a := full.symm ▸ hi
  have aj : j ∈ Set.range a := full.symm ▸ hj
  obtain ⟨p,hp⟩ := ai
  obtain ⟨q,hq⟩ := aj
  have diff : p ≠ q := fun e ↦ ne (hp.symm.trans ((congrArg a e).trans hq))
  apply Positions.fromStar inj full even sub
  apply starSlots t s Y f fr c a inj full even B sub (part (e i)) p q diff
  · rw [hp]
    exact ⟨x i,elem i,reads i,group i⟩
  rw [hq]
  exact ⟨x j,elem j,reads j,by unfold B; rw [eq]; exact group j⟩

theorem extract : Extract := extract_of_positions choosePositions

theorem compressionFlags : CompressionFlags := compressionFlags_of_extract extract

end GroupOptimization.GeneralDeltaIP.Device
