import GeneralDeltaChallenges.CylinderGraph

/-! # Contracting intervals consistently on every ring -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Site (d h : ℕ) := Fin (h+1) × Fin (d+1)
abbrev Step (d h : ℕ) := Site d h ⊕ (Fin h × Fin (d+1))

def origin : Step d h → Site d h := Sum.elim id (fun i ↦ (i.1.castSucc,i.2))
def dest : Step d h → Site d h :=
  Sum.elim (fun i ↦ (i.1,after d i.2)) (fun i ↦ (i.1.succ,i.2))

def contacts (h : ℕ) (i : Fin (d+1)) : Site d h := (0,i)

def fiber (q : Fin (d+1) → Fin (m+1)) (x : Site m h) :=
  {v : Site d h | v.1 = x.1 ∧ q v.2 = x.2}

def Grouped : Prop :=
  ∀ {d m : ℕ} (h : ℕ) (u : Fin (m+1) ↪o Fin (d+1)) (q : Fin (d+1) → Fin (m+1)),
    groups u q → Model origin dest Set.univ origin dest (fiber (h := h) q)

end GroupOptimization.GeneralDeltaIP.Cylinder
