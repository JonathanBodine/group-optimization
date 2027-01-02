import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.Distances
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.RegularSpaces
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

private theorem conn_read_le {F : Type} [Fintype F] (V : BinarySpace E) (X : Set E) (f : F → E) :
    conn (V.map (read (ZMod 2) f)) (f ⁻¹' X) ≤ conn V X := by
  let T := f ⁻¹' X
  let g := read (ZMod 2) (fun i : T ↦ (⟨f i.val, i.property⟩ : X))
  have hp : (proj V X).map g = proj (V.map (read (ZMod 2) f)) T := by
    rw [proj, proj, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  have hs : (sect V X).map g ≤ sect (V.map (read (ZMod 2) f)) T := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hz, rfl⟩ := Binary.mem_sectionSpace.mp hx
    exact Binary.mem_sectionSpace.mpr ⟨_, ⟨y, hy, rfl⟩,
      funext fun i ↦ congrFun hz ⟨f i.val, i.property⟩, rfl⟩
  have h := Binary.distance_map_le (sect V X) (proj V X) g
  erw [hp, Binary.distance_of_le (hs.trans (Binary.sectionSpace_le_project _ _)),
    Binary.distance_of_le (Binary.sectionSpace_le_project _ _)] at h
  exact (Nat.sub_le_sub_left (Submodule.finrank_mono hs) _).trans h

/-- Lemma 5.2 (Basic properties). Regularity is closed under sums, minors and duality.
Both distances contract under intersection and linear images and are dual invariant
metrics. Distance to regularity, connectivity and layer number are dual invariant and
minor monotone. The layer counts across a projection and opposite section add to at
most the original count. The preimage of X gives its cut on the surviving labels. -/
theorem basicProperties (V V' V'' : BinarySpace E) (X : Set E) :
    (Regular V → (∀ {F : Type} [Fintype F] (U : BinarySpace F), Regular U →
        Regular (directSum V U)) ∧
      (∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → Regular U) ∧
      Regular (dual V)) ∧
    ((∀ W, dist (V ⊓ W) (V' ⊓ W) ≤ dist V V' ∧ dsym (V ⊓ W) (V' ⊓ W) ≤ dsym V V') ∧
      dist V V'' ≤ dist V V' + dist V' V'' ∧ dsym V V'' ≤ dsym V V' + dsym V' V'' ∧
      dist (dual V) (dual V') = dist V V' ∧ dsym (dual V) (dual V') = dsym V V' ∧
      ∀ {F : Type} [Fintype F] (f : (E → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2)),
        dist (V.map f) (V'.map f) ≤ dist V V' ∧ dsym (V.map f) (V'.map f) ≤ dsym V V') ∧
    (dreg (dual V) = dreg V ∧
      ∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → dreg U ≤ dreg V) ∧
    (conn (dual V) X = conn V X ∧
      ∀ {F : Type} [Fintype F] (Y : Set E) (f : F ↪ ↥(Yᶜ)),
        conn ((sect V Yᶜ).map (read (ZMod 2) f)) ((Subtype.val ∘ f) ⁻¹' X) ≤ conn V X) ∧
    (layers (dual V) = layers V ∧
      (∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → layers U ≤ layers V) ∧
      layers (proj V X) + layers (sect V Xᶜ) ≤ layers V) := by
  obtain ⟨tri, symTri, images, _, _, _, _, dualDist, dualSym, _⟩ := distances V V' V'' X
  have reg := regularSpaces V V' X
  refine ⟨?_, ⟨?_, tri, symTri, dualDist, dualSym, images⟩, ⟨reg.2.1, ?_⟩,
    ⟨?_, ?_⟩, ⟨Flag.dual_eq V, ?_, Flag.concat V X⟩⟩
  · intro h
    refine ⟨fun U hu ↦ Binary.Regular.directSum h hu, ?_, (reg.1 h).1⟩
    rintro F _ U ⟨Y, f, rfl⟩
    exact Replication.regular f (((regularSpaces V V' Yᶜ).1 h).2.2)
  · exact fun W ↦ ⟨Binary.distance_inf_le V V' W,
      Nat.add_le_add (Binary.deficit_inf_le V V' W) (Binary.deficit_inf_le V' V W)⟩
  · rintro F _ U ⟨Y, f, rfl⟩
    exact (Replication.regularDistance_copies_le f _).trans (regularSpaces V V' Yᶜ).2.2.2.1
  · rw [conn_eq, conn_eq, dual_eq, Binary.cutOrder_dual]
  · intro F _ Y f
    apply (conn_read_le (sect V Yᶜ) (Subtype.val ⁻¹' X) f).trans
    rw [conn_eq, conn_eq]
    exact Binary.cutOrder_section_le V Yᶜ X
  · rintro F _ U ⟨Y, f, rfl⟩
    exact (Device.Reading.injective _ f.injective).trans
      ((Nat.le_add_left _ _).trans (Flag.concat V Y))

end GroupOptimization.DeltaModularIP
end
