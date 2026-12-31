import GeneralDeltaIP.WingRetain.Pins
import GeneralDeltaIP.WingOpen.Results

/-! # Copying the markers before suppressing the deleted labels

The coordinate map reads original labels in the deleted shore from
a dummy zero. Marker copies use the actual supplier coordinate even
when that supplier lies in the deleted shore. Locality on each retained
block justifies keeping that reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Retain

open Binary Replication Block
open scoped Classical

variable {ι C : Type} [Fintype ι] {V : Submodule (ZMod 2) (ι → ZMod 2)}
    {p : ι → C} {Y : Set ι} {T : Finset C} {g : ↥T → Ports ι}

theorem markers (locality : ∀ c : ↥T, Local (fiber p c.val) (g c))
    (apart : ∀ c : ↥T, Disjoint (fiber p c.val) Y)
    (r : ↥T × Fin 3 → ι) (reps : ∀ x ∈ V, ∀ c j, x (r (c,j)) = g c j x) :
    Expansion V (packet (keep V Yᶜ) g) := by
  let Z : Submodule (ZMod 2) (Unit → ZMod 2) := ⊥
  let pick : ι ⊕ ↥T × Fin 3 → Unit ⊕ ι :=
    Sum.elim (fun i ↦ if i ∈ Y then .inl () else .inr i) (fun cj ↦ .inr (r cj))
  have eq (x) (hx : x ∈ V) :
      read (ZMod 2) pick (Sum.elim (0 : Unit → ZMod 2) x) =
        packetMap g (Yᶜ.indicator x) := by
    funext i
    rcases i with i | ⟨c,j⟩
    · by_cases hi : i ∈ Y <;> simp [pick,packetMap,hi]
    exact (reps x hx c j).trans (locality c x _ (fun i hi ↦
      (Set.indicator_of_mem (show i ∈ Yᶜ from Set.disjoint_left.mp (apart c) hi) x).symm) j)
  suffices same : packet (keep V Yᶜ) g = copies (directSum Z V) pick by
    rw [same]
    exact (Expansion.refl.independent (show Regular Z from regular_bot)).read pick
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_keep_iff.mp hz
    exact mem_copies.mpr ⟨Sum.elim (0 : Unit → ZMod 2) x,mem_directSum.mpr ⟨Z.zero_mem,hx⟩,eq x hx⟩
  intro hy
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hy
  obtain ⟨zero,hx⟩ := mem_directSum.mp hz
  have split : z = Sum.elim (0 : Unit → ZMod 2) (z ∘ Sum.inr) := by
    funext i
    cases i with
    | inl u => exact congrFun (show z ∘ Sum.inl = 0 from zero) u
    | inr => rfl
  exact ⟨_,mem_keep_iff.mpr ⟨_,hx,rfl⟩,
    (eq _ hx).symm.trans (congrArg (read (ZMod 2) pick) split.symm)⟩

end GroupOptimization.GeneralDeltaIP.Wing.Retain
