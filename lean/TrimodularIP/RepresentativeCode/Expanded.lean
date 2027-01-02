import TrimodularIP.RepresentativeCode.Joined

/-! # Expanded coloring data for a bounded signed row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function
namespace Slots

variable {k : ℕ} {A : Mat ℚ n m} {D : Finset (Fin n)} {F : Fin k → Fin n → ℤ}
    {J : Finset (Fin k)} {r h a : Fin n → ℤ}

structure ExpansionData (A : Mat ℚ n m) (D : Finset (Fin n)) (F : Fin k → Fin n → ℤ)
    (J : Finset (Fin k)) (p : ℕ) (r h a : Fin n → ℤ) : Prop where
  unit : UnitSpace (image A)
  modulus : p = 2 ∨ p = 3
  copies : Copies F
  bound : ∀ q, Circuits.Circuit (image A) q → |h ⬝ᵥ q| ≤ 3
  character : Descends (image A) D p h a
  padded : Padded F J
  positive : ∃ x ∈ image A, support x ⊆ (D : Set (Fin n)) ∧ ∀ j ∈ J, 0 < realVec (F j) ⬝ᵥ x
  eval : ∀ v, realVec v ∈ image A → (∑ j, F j ⬝ᵥ v) + r ⬝ᵥ hide D v = h ⬝ᵥ v

namespace ExpansionData

variable (e : ExpansionData A D F J p r h a)
include e

theorem value {q : Fin (n+k) → ℤ} {v : Fin n → ℤ}
    (hv : realVec v ∈ image A) (he : blocks q = expandVec D F v) :
    Representatives.gain (marks n J) (extendZeros k r) ⬝ᵥ q = h ⬝ᵥ v := by
  rw [← blocks_dot,he,← e.eval v hv]
  simp only [dotProduct,Fintype.sum_sum_type,blocks_left,blocks_right,expanded_left,expanded_right]
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ J
    · simp [Representatives.gain,indicatorRow,hj,extendZeros]
    simp [Representatives.gain,indicatorRow,hj,e.padded _ hj]
  · apply sum_congr rfl
    intro i _
    simp [Representatives.gain,indicatorRow,extendZeros]

theorem descent :
    Descends (image (joined A D F)) (marks n J) p
      (Representatives.gain (marks n J) (extendZeros k r)) (extendZeros k a) := by
  intro w hw
  have hu : realVec (blocks w) ∈ expanded (image A) D F := (joined_matches _).mp hw
  obtain ⟨u,hu,he⟩ := latticeLift (e.copies.unit e.unit) hu
  obtain ⟨v,hv,rfl⟩ := graph_lattice hu
  have he' : blocks w = expandVec D F v := he.symm
  rw [e.value hv he',← blocks_dot,hide_int e.padded hw,he',hide_expand,graph_zero,
    blocks_zeros,dot_pad]
  exact e.character v hv

theorem setup_bound {q : Fin (n+k) → ℤ} (hq : Circuits.Circuit (image (joined A D F)) q) :
    |Representatives.gain (marks n J) (extendZeros k r) ⬝ᵥ q| ≤ 3 := by
  obtain ⟨u,hu,he⟩ := project_lift (e.copies.unit e.unit) (joined_matches.circuit hq)
  obtain ⟨v,hv,rfl⟩ := graph_lattice hu.elementary.mem
  rw [e.value hv he.symm]
  exact e.bound _ (e.copies.circuit hu)

theorem setup : ColoringSetup (image (joined A D F)) (marks n J) p (extendZeros k r) := by
  refine ⟨joined_matches.unit (unit_project (e.copies.unit e.unit) _),e.modulus,?_,
    fun _ ↦ e.setup_bound,?_,?_⟩
  · intro i hi
    cases i using Fin.addCases
    · exact (left _ hi).elim
    · simp [extendZeros]
  · obtain ⟨x,hx,hs,hpos⟩ := e.positive
    let y := hide (Sum.inl '' (D : Set (Fin n))) (graphMap F x)
    let z := y ∘ finSumFinEquiv.symm
    have he : blocks (n := n) (k := k) z = y := by ext; simp [blocks,z]
    have hl (i : Fin n) : z (i.castAdd k) = 0 := by
      change blocks z (.inl i) = 0
      rw [he]
      simpa [y,hide] using congrFun (hide_eq_zero.mpr hs) i
    have hr (j : Fin k) : z (j.natAdd n) = realVec (F j) ⬝ᵥ x := by
      change blocks z (.inr j) = _
      rw [he];simp [y]
    refine ⟨z,(joined_matches _).mpr (he.symm ▸ hide_mem _ (graphMap_mem F hx)),?_,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => exact (hl i).ge
      | right j =>
        rw [hr]
        by_cases hj : j ∈ J
        · exact (hpos _ hj).le
        simp [e.padded _ hj]
    · ext i
      cases i using Fin.addCases with
      | left i => simp [hl]
      | right j =>
        by_cases hj : j ∈ J
        · simp [hr,hj,(hpos _ hj).ne']
        simp [hr,hj,e.padded _ hj]
  intro w hw
  exact e.descent.vanish (mem_inside.mp hw).1 (by simpa using (mem_inside.mp hw).2)

theorem prices {b : Fin n → ℚ} (hb : 0 ≤ b)
    (hc : Covers (project (image A) D) p a (fun i ↦ (b i : ℝ)) 18) :
    Prices (inside (project (image (joined A D F)) (marks n J)) (support (extendZeros k r))ᶜ)
      p (extendZeros k a) (charge (extendZeros k b)) (1/12) 18 := by
  have hcast : (fun i ↦ ((extendZeros k b i : ℚ) : ℝ)) = extendZeros k (fun i ↦ (b i : ℝ)) := by
    ext i
    cases i using Fin.addCases <;> simp [extendZeros]
  refine ⟨fun x _ hx ↦ dotProduct_nonneg_of_nonneg
    (fun i ↦ by simpa using extend_nn k hb i) hx,?_,by norm_num,by norm_num⟩
  intro q hq hn hch
  have hq' := (exterior e.padded).circuit (circuit_inside hq)
  obtain ⟨v,hv,he⟩ := graph_lattice hq'.elementary.mem
  rw [← he] at hq'
  have hcv := Copies.circuit (F := (0 : Fin k → Fin n → ℤ)) (fun _ ↦ .inl rfl) hq'
  have hv' : 0 ≤ v := fun i ↦ by
    have hh : 0 ≤ blocks q (.inl i) := hn (i.castAdd k)
    rw [← he] at hh
    exact hh
  rw [← blocks_dot,blocks_zeros,← he,graph_zero,dot_pad] at hch
  change _ ≤ (fun i ↦ ((extendZeros k b i : ℚ) : ℝ)) ⬝ᵥ realVec q
  rw [hcast,← blocks_dot,blocks_zeros]
  change _ ≤ _ ⬝ᵥ realVec (blocks q)
  rw [← he,graph_zero,cast_pad,dot_pad]
  exact hc _ hcv hv' hch

end ExpansionData
end Slots
end GroupOptimization.TrimodularIP.RepresentativeCode
