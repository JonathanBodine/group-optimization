import GeneralDeltaIP.Paper3.PhysicalData
import GeneralDeltaChallenges.Paper3Menger
import GroupOptimization.Graphic.GridProgram
import GeneralDeltaIP.Paper3.WallProgramPrune

/-! # Flattening the diamond digraph on indexed vertices -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


def count (n : ℕ) := (2*n+1)*(2*n+1)

def num (n : ℕ) : Place n ≃ Fin (count n) := finProdFinEquiv

def arcs (w : Bits (Tile n)) (u : Bits (Place n)) (x y : Fin (count n)) :=
  arrows w u ((num n).symm x) ((num n).symm y)

def west (n : ℕ) := (num n).symm ⁻¹' front n
def east (n : ℕ) := (num n).symm ⁻¹' back n

def ready (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  M.flag (arcs w u) (west n) (east n) m

def patch (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  num n ⁻¹' M.A (arcs w u) (west n) (east n) m

def paths (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  M.D (arcs w u) (west n) (east n) m

theorem separated (M : Menger.Routine) {w : Bits (Tile n)} {u : Bits (Place n)}
    (no : ¬ ready M w u m) : ∃ B, Line w u m (patch M w u m) B := by
  let A := M.A (arcs w u) (west n) (east n) m
  let B := M.B (arcs w u) (west n) (east n) m
  obtain ⟨h,small⟩ := M.split _ _ _ _ no
  refine ⟨num n ⁻¹' B,⟨?_,?_,?_,?_⟩,?_⟩
  · change num n ⁻¹' A ∪ num n ⁻¹' B = _
    rw [← Set.preimage_union,show A ∪ B = _ from h.cover,Set.preimage_univ]
  · intro p hp
    exact h.first (by simpa [west] using hp : num n p ∈ west n)
  · intro p hp
    exact h.last (by simpa [east] using hp : num n p ∈ east n)
  · intro p q hp hq e
    exact h.forbid _ _ hp hq (by simpa [arcs] using e)
  change (num n ⁻¹' A ∩ num n ⁻¹' B).ncard ≤ m
  rw [← Set.preimage_inter]
  exact (Set.ncard_le_ncard_of_injOn (num n) (fun _ h ↦ h) (num n).injective.injOn).trans small

section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

theorem dim (d : SP E fun i ↦ .idx (n i)) : SP E fun i ↦ .idx (2*n i+1) :=
  ((Run.const E 2).mul d).add (Run.one E)

theorem size (d : SP E fun i ↦ .idx (n i)) : SP E fun i ↦ .idx (count (n i)) :=
  (dim d).mul (dim d)

theorem numbers (d : SP E fun i ↦ .idx (n i))
    (a : SP E fun i ↦ .idx (p i).1.val) (b : SP E fun i ↦ .idx (p i).2.val) :
    SP E fun i ↦ .idx (num (n i) (p i)).val :=
  b.add ((dim d).mul a)

theorem parts (d : SP E fun i ↦ .idx (n i)) (j : SP E fun i ↦ .idx (x i).val) :
    SP E (fun i ↦ .idx ((num (n i)).symm (x i)).1.val) ∧
    SP E (fun i ↦ .idx ((num (n i)).symm (x i)).2.val) := by
  let p := fun i ↦ (num (n i)).symm (x i)
  have k : SP E (fun i ↦ .idx (Graphic.Grid.pack (p i).1 (p i).2).val) := by
    refine j.congr fun i ↦ ?_
    change Value.idx (x i).val = Value.idx (num (n i) (p i)).val
    simp only [p,Equiv.apply_symm_apply]
  exact ⟨((dim d).gridRow (dim d) k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (2*n i+1)).val)
      (Graphic.Grid.row_pack (p i).1 (p i).2),
    ((dim d).unpackVertex (dim d) k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (2*n i+1)).val)
      (Graphic.Grid.col_pack (p i).1 (p i).2)⟩

theorem westCode (d : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .mask (west (n i)).toFinset := by
  refine (size d).mask fun F l j ↦ ?_
  exact ((parts (x := fun i ↦ i.2) (d.pull l) j).1.eq (Run.zero F)).iff fun i ↦ by
    rw [Set.mem_toFinset]; rfl

theorem eastCode (d : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .mask (east (n i)).toFinset := by
  refine (size d).mask fun F l j ↦ ?_
  exact ((parts (x := fun i ↦ i.2) (d.pull l) j).1.eq ((Run.const F 2).mul (d.pull l))).iff
    fun i ↦ by rw [Set.mem_toFinset]; rfl

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
