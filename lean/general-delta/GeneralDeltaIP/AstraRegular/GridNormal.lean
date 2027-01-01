import GeneralDeltaIP.AstraRegular.GridAssign

/-! # Normalizing the circuits while preserving the assigned columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P : Set (Set E)}

def Normal (U : Space 𝕜 E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, ∀ x ∈ U, response x C = 0

omit [Fintype E] in
theorem scaled_center (a : E → 𝕜ˣ) (U : Space 𝕜 E) (J : Set E) :
    center (scale a U) J = scale a (center U J) := by
  ext y
  constructor
  · intro h
    obtain ⟨⟨x,hx,rfl⟩,hz⟩ := mem_center_iff.mp h
    exact ⟨x,mem_center_iff.mpr ⟨hx,fun i hi ↦ (mul_eq_zero.mp (show ↑(a i) * x i = 0 from
      hz i hi)).resolve_left (a i).ne_zero⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hx,hz⟩ := mem_center_iff.mp hx
  exact mem_center_iff.mpr ⟨⟨x,hx,rfl⟩,fun i hi ↦ mul_eq_zero_of_right _ (hz i hi)⟩

theorem scaled_rank (a : E → 𝕜ˣ) (U : Space 𝕜 E) (S : Set E) :
    rk (scale a U) S = rk U S := by
  have le (b : E → 𝕜ˣ) (W : Space 𝕜 E) : rk (scale b W) S ≤ rk W S := by
    change finrank 𝕜 (Replication.copies (scale b W) (Subtype.val : S → E)) ≤ _
    rw [scaled_read]
    exact Submodule.finrank_map_le _ _
  refine le_antisymm (le a U) ?_
  simpa only [scaled_mul,inv_mul_cancel,scaled_one] using le a⁻¹ (scale a U)

theorem OmitBoth.scaleBy {n : ℕ} (h : OmitBoth n U) (a : E → 𝕜ˣ) :
    OmitBoth n (scale a U) := by
  rw [OmitBoth,scaled_dual]
  constructor
  · intro bad
    apply h.1
    simpa only [scaled_mul,inv_mul_cancel,scaled_one] using bad.rescale a⁻¹
  intro bad
  apply h.2
  simpa only [scaled_mul,mul_inv_cancel,scaled_one] using bad.rescale a

theorem Direct.scaleBy (h : Direct U P) (a : E → 𝕜ˣ) : Direct (scale a U) P := by
  refine ⟨h.toPieces,fun C c ↦ ⟨?_,?_⟩,?_⟩
  · rw [scaled_rank]
    exact (h.circuit C c).dep
  · intro S sub
    rw [scaled_rank]
    exact (h.circuit C c).minimal S sub
  intro C c
  simp only [overlap,scaled_rank]
  exact h.skew C c

theorem Assigned.scaleBy {K : Set (Set E × Set E)} {L : Set E × Set E → Set E}
    {c : ℕ} {Y : Set E} (h : Assigned U Y K L c) (a : E → 𝕜ˣ) :
    Assigned (scale a U) Y K L c := by
  refine ⟨fun q hq ↦ ?_,h.size,h.apart⟩
  obtain ⟨off,span,first,last⟩ := h.cols q hq
  refine ⟨off,?_,?_,?_⟩
  · simpa only [hull,scaled_rank] using span
  · rwa [scaled_center,scaled_rank]
  rwa [scaled_center,scaled_rank]

theorem Direct.normalize (h : Direct U P) : ∃ a, Normal (scale a U) P := by
  choose! v nz zero using fun C c ↦ (dep_iff_response U C).mp (h.circuit C c).dependency
  let a (i : E) := if m : ∃ C ∈ P, i ∈ C then
    Units.mk0 (v m.choose i) (nz _ m.choose_spec.1 i m.choose_spec.2) else 1
  refine ⟨a,fun C c ↦ ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine (Bad.equal_on _ (x * v C) C ?_).trans (zero _ c _ hx)
  intro i hi
  have m : ∃ D ∈ P, i ∈ D := ⟨C,c,hi⟩
  have eq : m.choose = C := by
    by_contra ne
    exact Set.disjoint_left.mp (h.apart _ m.choose_spec.1 _ c ne) m.choose_spec.2 hi
  change ↑(a i) * x i = x i * v C i
  simp only [a,dite_eq_left m,Units.val_mk0,eq,mul_comm]

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
