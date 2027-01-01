import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.BinaryProduct.Results
import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.Paper3.WallProgramCode

/-! # A uniform outside-row oracle

When every saturated row lies in the target, the output is the zero
word. This convention makes the balanced crop a total operation.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open BinaryCode

variable {Ω : Type} {E : Env Ω} {r h n : Ω → ℕ}
  {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
  {B : ∀ i, Matrix (Fin (h i)) (Fin (n i)) (ZMod 2)}
  {z : ∀ i, Fin (n i) → ZMod 2}

theorem outsideTest (b : SP E fun i ↦ matrix (B i)) (v : SP E fun i ↦ vector (z i)) :
    SP E fun i ↦ .bit (decide (z i ∉ space (B i))) := by
  have d := dualCode v.len b
  refine (v.len.any (R := fun i j ↦ checks (B i) j ⬝ᵥ z i ≠ 0)
    (fun _ l j ↦ dot ((d.pull l).get (i := fun i ↦ i.2) j) (v.pull l))).iff fun i ↦ ?_
  rw [← Binary.dual_dual (space (B i)),← dual,mem_dual_space]
  exact Function.ne_iff.symm

def outside {r h n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) :=
  if t : ∃ j, A j ∉ space B then A (pick t) else 0

theorem outsideCode (a : SP E fun i ↦ matrix (A i)) (b : SP E fun i ↦ matrix (B i))
    (size : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ vector (outside (A i) (B i)) := by
  have test := a.len.any (R := fun i j ↦ A i j ∉ space (B i)) fun _ l j ↦
    outsideTest (b.pull l) ((a.pull l).get (i := fun i ↦ i.2) j)
  refine test.branchOn ?_ ?_
  · intro F l
    have pos := (a.len.pull l).selectIndex (R := fun i j ↦ A i.val j ∉ space (B i.val))
      (fun i ↦ i.property) fun _ k j ↦
        outsideTest (b.pull (k.trans l)) ((a.pull (k.trans l)).get (i := fun i ↦ i.2) j)
    exact ((a.pull l).get (i := fun i ↦ pick i.property) pos).congr fun i ↦ by
      rw [outside,dite_eq_left i.property]
  intro F l
  have empty : SP F (fun i ↦ vector (0 : Fin (n i.val) → ZMod 2)) :=
    (size.pull l).vec fun G _ _ ↦ (Run.no G).congr fun _ ↦ by simp
  exact empty.congr fun i ↦ by rw [outside,dite_eq_right i.property]

theorem outsideWord {D : ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (a : SP E fun i ↦ .integerMatrix (H i)) (b : SP E fun i ↦ matrix (B i))
    (size : SP E fun i ↦ .idx (n i)) (bound : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) :
    ∃ w : ∀ i, Fin (n i) → ZMod 2, (SP E fun i ↦ vector (w i)) ∧
      ∀ i, w i ∈ Saturation.modTwo (Cap.rowSpace (H i)) ∧
        (w i ∈ space (B i) → Saturation.modTwo (Cap.rowSpace (H i)) ≤ space (B i)) := by
  obtain ⟨C,c,h⟩ := RecoverRegular.saturatedCode D (H := H) (size.both a)
    (fun i ↦ Cap.rho_le_iff.mp (bound i))
  refine ⟨_,outsideCode c b size,fun i ↦ ?_⟩
  rw [← h i,outside]
  split
  · rename_i t
    exact ⟨Submodule.subset_span ⟨_,rfl⟩,fun x ↦ (pick_spec t x).elim⟩
  rename_i t
  exact ⟨Submodule.zero_mem _,fun _ ↦ Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact by_contra fun bad ↦ t ⟨j,bad⟩)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
