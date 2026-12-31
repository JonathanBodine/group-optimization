import GeneralDeltaChallenges.WallGraphShell

/-! # Sliding a square past the finitely many path ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem clearFrame : ClearFrame := by
  intro p g
  let d := spacing p
  let gap := g + d + d + 4
  refine ⟨d + 4 + (p*p*2)*gap + g + d + 4,?_⟩
  intro M V a b X h W C big
  let t := fun i : Fin (p*p*2+1) ↦ d + 4 + i.val*gap
  let level := fun i ↦ row (owner W.d (C.tip i))
  have free : ∃ i, ∀ z, ¬(t i ≤ level z + d ∧ level z ≤ t i + g + d) := by
    by_contra! bad
    choose f hf using bad
    have order (i j) (ij : i < j) : level (f i) < level (f j) := by
      have mul := Nat.mul_le_mul_right gap (show i.val+1 ≤ j.val from ij)
      rw [Nat.succ_mul] at mul
      have first := hf i
      have last := hf j
      unfold t at first last
      unfold gap at *
      omega
    have inj : Injective f := by
      intro i j eq
      rcases lt_trichotomy i j with lt | mid | gt
      · exact ((order i j lt).ne (congrArg level eq)).elim
      · exact mid
      exact ((order j i gt).ne (congrArg level eq.symm)).elim
    have size := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at size
    have := C.count
    omega
  obtain ⟨i,no⟩ := free
  have bound : t i + g + d + 4 ≤ h := by
    have mul := Nat.mul_le_mul_right gap (show i.val ≤ p*p*2 by omega)
    unfold t
    omega
  have left : d + 4 ≤ t i := Nat.le_add_right _ _
  refine ⟨t i,by omega,by omega,?_⟩
  intro z outside
  have off : owner W.d z ∉ frame h (t i) g := fun mem ↦ outside ⟨_,mem,rfl⟩
  simp only [frame,Set.mem_ofPred_eq] at off
  change admissible W C.tip d z
  constructor
  · unfold inside
    omega
  intro j near
  apply no j
  unfold level
  unfold far within close at near
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
