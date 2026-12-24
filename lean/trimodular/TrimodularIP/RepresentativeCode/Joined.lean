import TrimodularIP.RepresentativeCode.Blocks

/-! # Columns of the expanded space with optional zero slots -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function

namespace Slots

variable {k : ℕ} {A : Mat ℚ n m} {D : Finset (Fin n)} {F : Fin k → Fin n → ℤ}
    {J : Finset (Fin k)} {G : Fin k → Fin n → ℤ}

def joined (A : Mat ℚ n m) (D : Finset (Fin n)) (F : Fin k → Fin n → ℤ) : Mat ℚ (n+k) m :=
  of (Fin.append (fun i ↦ erased A D i) (fun j ↦ (overQ (of F) * A) j))

theorem joined_mul (x : Fin m → ℝ) :
    blocks (extend (joined A D F) *ᵥ x) =
      hide (Sum.inl '' (D : Set (Fin n))) (graphMap F (extend A *ᵥ x)) := by
  ext i
  cases i with
  | inl i =>
    change extend (joined A D F) (i.castAdd k) ⬝ᵥ x = _
    rw [show extend (joined A D F) (i.castAdd k) = extend (erased A D) i by
      ext j; simp [joined,extend]]
    change (extend (erased A D) *ᵥ x) i = _
    rw [erased_eq];simp [hide]
  | inr j =>
    change extend (joined A D F) (j.natAdd n) ⬝ᵥ x = _
    rw [show extend (joined A D F) (j.natAdd n) = extend (overQ (of F) * A) j by
      ext i; simp [joined,extend]]
    change (extend (overQ (of F) * A) *ᵥ x) j = _
    rw [extend_mul,← mulVec_mulVec]
    simp [hide,extend,overQ,mulVec,dotProduct]

theorem joined_matches :
    Matches (image (joined A D F)) (expanded (image A) D F) := by
  intro y
  rw [image_iff,expanded,mem_project]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,graphMap_mem F (image_iff.mpr ⟨x,rfl⟩),(joined_mul _).symm⟩
  rintro ⟨u,hu,he⟩
  obtain ⟨z,hz,rfl⟩ := graph_mem.mp hu
  obtain ⟨x,rfl⟩ := image_iff.mp hz
  exact ⟨x,blocks_inj n k ((joined_mul _).trans he)⟩

def marks (n : ℕ) (J : Finset (Fin k)) :=
  J.map ⟨Fin.natAdd n,Fin.natAdd_injective k n⟩

@[simp] theorem left (i : Fin n) : i.castAdd k ∉ marks n J := by
  simp [marks]
  intro x _ h
  have := congrArg Fin.val h
  simp at this
  omega

@[simp] theorem right (j : Fin k) : j.natAdd n ∈ marks n J ↔ j ∈ J := by
  simp [marks]

def Padded (F : Fin k → Fin n → ℤ) (J : Finset (Fin k)) := ∀ j ∉ J, F j = 0

theorem hide_eq (h : Padded F J) {y} (hy : y ∈ image (joined A D F)) :
    blocks (hide (marks n J) y) =
      hide (internal (Fin n) (Fin k)) (blocks y) := by
  have hh := joined_matches _ |>.mp hy
  obtain ⟨v,hv,he⟩ := mem_project.mp hh
  obtain ⟨x,_,rfl⟩ := graph_mem.mp hv
  ext i
  cases i with
  | inl i => simp
  | inr j =>
    by_cases hj : j ∈ J
    · simp [hj]
    have hz := congrFun he (.inr j)
    simpa [hj] using (show y (j.natAdd n) = 0 by simpa [h j hj] using hz.symm)


theorem exterior (h : Padded F J) :
    Matches (project (image (joined A D F)) (marks n J))
      (graph (project (image A) D) (0 : Fin k → Fin n → ℤ)) := by
  rw [← expanded_project (image A) D F]
  intro x
  rw [mem_project,mem_project]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(joined_matches _).mp hy,(hide_eq h hy).symm⟩
  rintro ⟨y,hy,he⟩
  let z := y ∘ finSumFinEquiv.symm
  have hz : blocks (n := n) (k := k) z = y := by ext; simp [blocks,z]
  have hm : z ∈ image (joined A D F) := (joined_matches _).mpr (hz.symm ▸ hy)
  refine ⟨z,hm,blocks_inj n k ?_⟩
  rw [hide_eq h hm,hz,he]

theorem hide_int (h : Padded F J) {v} (hv : realVec v ∈ image (joined A D F)) :
    blocks (hide (marks n J) v) =
      hide (internal (Fin n) (Fin k)) (blocks v) := by
  have he := hide_eq h hv
  rw [hide_realVec] at he
  change realVec _ = hide _ (realVec _) at he
  rw [hide_realVec] at he
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun he i)

end Slots
end GroupOptimization.TrimodularIP.RepresentativeCode
