import GeneralDeltaIP.Paper6.Inner
import GeneralDeltaIP.Paper6.Blocks

/-! # Selecting a nonzero block of the residual and extending its ray by zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP Circuits
open scoped Classical

variable {m n Δ : ℕ} {A : Mat ℤ m n}

theorem DiagonalBlock.restrictInt (B : DiagonalBlock A Δ) (v : Vec ℤ n) (i : Fin B.r) :
    (A *ᵥ v) (B.R i) = (B.matrix *ᵥ (v ∘ B.C)) i := by
  simp only [mulVec,dotProduct]
  rw [← sum_subset (subset_univ (univ.image B.C)) (fun j _ hj ↦
    show A (B.R i) j * v j = 0 from by
      have out : j ∉ Set.range B.C := fun ⟨k,hk⟩ ↦ hj (mem_image.mpr ⟨k,mem_univ k,hk⟩)
      simp [B.right i j out])]
  exact sum_image B.C.injective.injOn

theorem rank_of_full (hf : LinearIndependent ℝ (realMat A).col) : (overQ A).rank = n := by
  have hr : LinearIndependent ℚ (overQ A).col := (Distance.integer_independent ℚ A).mpr
    ((Distance.integer_independent ℝ A).mp hf)
  rw [rank_eq_finrank_span_cols,finrank_span_eq_card hr,Fintype.card_fin]

namespace Peel

def pieceState (B : DiagonalBlock A Δ) (x : Vec ℤ n)
    (hit : ∃ i, (A *ᵥ x) (B.R i) ≠ 0) : Active B.matrix :=
  ⟨x ∘ B.C,by
    obtain ⟨i,hi⟩ := hit
    rw [B.restrictInt] at hi
    exact fun e ↦ hi (congrFun e i)⟩

def fromBlock (B : DiagonalBlock A Δ) (x : Vec ℤ n)
    (hit : ∃ i, (A *ᵥ x) (B.R i) ≠ 0) : Vec ℤ n :=
  Function.extend B.C (ray (rank_of_full B.full) (pieceState B x hit)) 0

def Usable (A : Mat ℤ m n) (Δ : ℕ) (x y : Vec ℤ n) :=
  Along (A *ᵥ y) (A *ᵥ x) ∧ (∀ i, ((A *ᵥ y) i).natAbs ≤ Δ) ∧
    (A *ᵥ x ≠ 0 → ∃ i, Hits (A *ᵥ x) (A *ᵥ y) i)

theorem fromBlock_ok (B : DiagonalBlock A Δ) (x : Vec ℤ n)
    (hit : ∃ i, (A *ᵥ x) (B.R i) ≠ 0) : Usable A Δ x (fromBlock B x hit) := by
  let v := pieceState B x hit
  let a := rank_of_full B.full
  let y := ray a v
  have hin (i : Fin B.r) :
      (A *ᵥ fromBlock B x hit) (B.R i) = (B.matrix *ᵥ y) i := by simpa [fromBlock,y,v,a] using B.inside y i
  have off (i : Fin m) (hi : i ∉ Set.range B.R) :
      (A *ᵥ fromBlock B x hit) i = 0 := by simpa [fromBlock,y,v,a] using B.outside y i hi
  have p := rayAlong a v
  refine ⟨⟨fun i hi ↦ ?_,fun i ↦ ?_⟩,fun i ↦ ?_,fun _ ↦ ?_⟩
  · by_cases h : i ∈ Set.range B.R
    · obtain ⟨j,rfl⟩ := h
      rw [hin]
      rw [B.restrictInt] at hi
      exact p.1 _ hi
    exact off i h
  · by_cases h : i ∈ Set.range B.R
    · obtain ⟨j,rfl⟩ := h
      rw [hin,B.restrictInt]
      exact p.2 _
    simp [off i h]
  · by_cases h : i ∈ Set.range B.R
    · obtain ⟨j,rfl⟩ := h
      rw [hin]
      exact rayBound a v B.minors j
    simp [off i h]
  obtain ⟨i,hi⟩ := rayHit a v
  refine ⟨B.R i,?_⟩
  rw [Hits,hin,B.restrictInt]
  exact hi

def index (x : Vec ℤ n) (h : A *ᵥ x ≠ 0) : Fin m := pick (Function.ne_iff.mp h)

variable (C : Covering A Δ)

theorem index_hit (x : Vec ℤ n) (h : A *ᵥ x ≠ 0) :
    ∃ i, (A *ᵥ x) ((C.block (index x h)).R i) ≠ 0 := by
  obtain ⟨i,e⟩ := C.through (index x h)
  exact ⟨i,by rw [e]; exact pick_spec (Function.ne_iff.mp h)⟩

def chooseRay (x : Vec ℤ n) : Vec ℤ n :=
  if h : A *ᵥ x ≠ 0 then fromBlock (C.block (index x h)) x (index_hit C x h) else 0

theorem chooseRay_ok (x : Vec ℤ n) : Usable A Δ x (chooseRay C x) := by
  rw [chooseRay]
  split
  · exact fromBlock_ok _ _ _
  rename_i h
  refine ⟨⟨fun _ _ ↦ by simp,fun _ ↦ by simp⟩,fun _ ↦ by simp,fun nz ↦ (h nz).elim⟩

end Peel

end GroupOptimization.GeneralDeltaIP.Paper.S6
