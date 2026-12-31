import GeneralDeltaChallenges.Replication
import GeneralDeltaIP.Regularity.Distance
import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Saturation.Basis

/-! # Linear images under coordinate replication -/

namespace GroupOptimization.GeneralDeltaIP.Replication

open Module Matrix Binary Saturation

variable {ι κ η K : Type} [Field K] {π : κ → ι} {r : ℕ}

@[simp] theorem read_apply (π : κ → ι) (x : ι → K) (j : κ) :
    read K π x j = x (π j) := rfl

theorem mem_copies {x : κ → K} {U : Submodule K (ι → K)} :
    x ∈ copies U π ↔ ∃ y ∈ U, read K π y = x := Iff.rfl

theorem read_injective (hπ : Function.Surjective π) :
    Function.Injective (read K π) := by
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := hπ i
  exact congrFun h j

@[simp] theorem copies_id (U : Submodule K (ι → K)) : copies U id = U := by
  change U.map LinearMap.id = U
  exact Submodule.map_id _

theorem copies_comp (U : Submodule K (ι → K)) (π : κ → ι) (σ : η → κ) :
    copies (copies U π) σ = copies U (π ∘ σ) := by
  unfold copies
  rw [← Submodule.map_comp]
  rfl

theorem copies_leftInverse (U : Submodule K (ι → K)) {σ : ι → κ}
    (h : Function.RightInverse σ π) : copies (copies U π) σ = U := by
  rw [copies_comp,show π ∘ σ = id from funext h,copies_id]

/-- The same calculation applies over the rationals and over the binary field. -/
theorem span_read (A : Matrix (Fin r) ι ℤ) (π : κ → ι) :
    Submodule.span K (Set.range ((A.submatrix id π).map (Int.castRingHom K)).row) =
      copies (Submodule.span K (Set.range (A.map (Int.castRingHom K)).row)) π := by
  rw [copies,Submodule.map_span,← Set.range_comp]
  rfl

theorem presents (hπ : Function.Surjective π) {L : Submodule ℚ (ι → ℚ)}
    {A : Matrix (Fin r) ι ℤ} (hA : Cap.Presents A L) :
    Cap.Presents (A.submatrix id π) (copies L π) := by
  refine ⟨hA.1.map' (read ℚ π) (LinearMap.ker_eq_bot.mpr (read_injective hπ)),?_⟩
  rw [← hA.2]
  exact span_read A π

theorem regular (π : κ → ι) {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : Regular U) :
    Regular (copies U π) := by
  obtain ⟨r,A,ht,rfl⟩ := h
  exact ⟨r,A.submatrix id π,ht.submatrix _ _,span_read _ _⟩

theorem copies_modTwo_le (π : κ → ι) (L : Submodule ℚ (ι → ℚ)) :
    copies (modTwo L) π ≤ modTwo (copies L π) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hx
  exact mem_modTwo.mpr ⟨z ∘ π,mem_copies.mpr ⟨_,hz,rfl⟩,rfl⟩

/-- Every integer point on a replicated rational space is constant on each
fibre. Selecting one copy per label recovers the original integer point. -/
theorem modTwo_copies (hπ : Function.Surjective π) (L : Submodule ℚ (ι → ℚ)) :
    modTwo (copies L π) = copies (modTwo L) π := by
  refine le_antisymm ?_ (copies_modTwo_le π L)
  obtain ⟨σ,hσ⟩ := hπ.hasRightInverse
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hy
  obtain ⟨x,hx,he⟩ := mem_copies.mp hz
  have h (j : κ) : x (π j) = (z j : ℚ) := congrFun he j
  have hin (i : ι) : (z (σ i) : ℚ) = x i := (h (σ i)).symm.trans (congrArg x (hσ i))
  refine mem_copies.mpr ⟨fun i ↦ (z (σ i) : ZMod 2),mem_modTwo.mpr
    ⟨z ∘ σ,?_,rfl⟩,?_⟩
  · change (fun i ↦ (z (σ i) : ℚ)) ∈ L
    rwa [funext hin]
  · ext j
    have hij := Int.cast_injective (α := ℚ) ((hin (π j)).trans (h j))
    simp [hij]

variable [Fintype ι] [Fintype κ]

theorem regularDistance_copies_le (π : κ → ι) (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance (copies U π) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact ((regular π hR).bound _).trans ((distance_map_le U R (read _ π)).trans_eq he)

theorem regularDistance_copies (hπ : Function.Surjective π)
    (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    regularDistance (copies U π) = regularDistance U := by
  obtain ⟨σ,hσ⟩ := hπ.hasRightInverse
  refine le_antisymm (regularDistance_copies_le π U) ?_
  exact (congrArg regularDistance (copies_leftInverse U hσ).symm).trans_le
    (regularDistance_copies_le σ _)

theorem d₂_copies (hπ : Function.Surjective π) (L : Submodule ℚ (ι → ℚ)) :
    d₂ (copies L π) = d₂ L := by
  rw [d₂,modTwo_copies hπ,regularDistance_copies hπ]
  rfl

end GroupOptimization.GeneralDeltaIP.Replication
