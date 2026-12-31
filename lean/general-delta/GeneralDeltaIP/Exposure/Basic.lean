import GeneralDeltaIP.Exposure.Markers
import GeneralDeltaIP.Two.Basic
import GeneralDeltaIP.Regularity.Lift

/-! # A TU augmented chart gives the order-two compression

Both old blocks inherit total unimodularity by restriction. Their binary
row spaces therefore agree with the respective saturated reductions.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Exposure

open Matrix Binary Replication Saturation Splitting

variable {κ : Type} {r : ℕ} {A : Matrix (Fin r) κ ℤ}
  {T : Matrix (Fin 2) κ ℤ} {J : Fin r → κ} {a : Fin 3 → κ}
  {S P : Submodule ℚ (κ → ℚ)}

theorem private_tu (ht : (augmented A T).IsTotallyUnimodular) :
    A.IsTotallyUnimodular := by
  let f : Fin r → Fin (r+2) := fun i => finSumFinEquiv (.inl i)
  have he : (augmented A T).submatrix f Sum.inl = A := by
    ext i j
    simp [augmented, f]
  rw [← he]
  exact ht.submatrix _ _

theorem projection (A : Matrix (Fin r) κ ℤ) (T : Matrix (Fin 2) κ ℤ) :
    copies (Binary.rowSpace (augmented A T)) Sum.inl = Binary.rowSpace (stack A T) := by
  rw [copies, Binary.rowSpace, Submodule.map_span, ← Set.range_comp]
  rfl

theorem Chart.private_basis [Fintype κ] (hc : Chart S P J A T)
    (ht : (augmented A T).IsTotallyUnimodular) :
    Function.Bijective (fun x : modTwo S => fun i => x.val (J i)) := by
  have hb : CoordinateBasis S J := ⟨A, hc.sectionBasis, by simp [Cap.magnitude, hc.identity]⟩
  have hs := (tu_lift (private_tu ht)).1
  rw [hc.sectionBasis.2] at hs
  exact (hb.bijective hs).2

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)} {X : Set ι}

theorem binary_witness {J : Fin r → X} {a : Fin 3 → X}
    {A : Matrix (Fin r) X ℤ} {T : Matrix (Fin 2) X ℤ}
    (hc : Chart (sectionSpace L X) (project L X) J A T) (he : Exposes T a)
    (ht : (augmented A T).IsTotallyUnimodular)
    (hs : sectionSpace (modTwo L) X = modTwo (sectionSpace L X))
    (hp : project (modTwo L) X = modTwo (project L X)) :
    Two.Augmented (modTwo L) X J a := by
  classical
  refine ⟨hc.disjoint he, he.injective, Binary.rowSpace (augmented A T),
    ⟨_, _, ht, rfl⟩, marker_triangle A T, ?_, ?_, hc.read_markers he⟩
  · have htu : (stack A T).IsTotallyUnimodular := ht.submatrix id Sum.inl
    rw [projection, hp, ← hc.projectionBasis.2, (tu_lift htu).2]
  · intro u
    rw [zero_section, hs, ← hc.sectionBasis.2, (tu_lift (private_tu ht)).2]

theorem fromChart : FromChart := by
  classical
  intro ι _ L X r J a A T hc he ht hs hp
  have hw := binary_witness hc he ht hs hp
  exact ⟨hw, Two.compression L X J a hs (hc.private_basis ht) hw⟩

end GroupOptimization.GeneralDeltaIP.Exposure
