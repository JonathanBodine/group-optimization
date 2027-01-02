import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.ProgramBounds
import GroupOptimization.DeltaModularIP.Shared.WallGraph.Block
import Mathlib.Order.Interval.Set.Nat

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Set

-- Restrict the search for a simple path to the reachable component.
theorem findingRuralCompassWithApex_aux_path {X : Set U} {Y : Set E} {x y : U} (walk : G.reaches X Y x y) :
    ∃ P : Path G, P.between x y ∧ range P.v ⊆ X ∧ range P.e ⊆ Y := by
  let C := {u | G.reaches X Y x u}
  have start : x ∈ C := ⟨walk.1,walk.1,.refl⟩
  have tie : Shared.WallGraph.Tied G.tail G.head Y C := by
    intro w hw
    have same (u) (hu : u ∈ C) : w x = w u := by
      have p := hu.2.2
      clear hu
      induction p with
      | refl => rfl
      | tail prev step ih =>
        obtain ⟨a,b,c⟩ := step
        exact ih.trans (hw _ ⟨walk.1,a,prev⟩ _ ⟨walk.1,b,prev.tail ⟨a,b,c⟩⟩ c)
    exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)
  obtain ⟨m,p,⟨inj,step⟩,a,b,sub⟩ := Shared.WallGraph.travel _ _ _ _ tie x start y walk
  choose f mem hf using step
  have fi : Injective f := by
    intro i j eq
    have s := hf i
    rw [eq] at s
    rcases s with ⟨s,t⟩|⟨s,t⟩ <;> rcases hf j with ⟨u,v⟩|⟨u,v⟩ <;>
      have l := congrArg Fin.val (inj (s.symm.trans u)) <;>
      have r := congrArg Fin.val (inj (t.symm.trans v)) <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at l r <;> omega
  exact ⟨⟨m,⟨p,inj⟩,⟨f,fi⟩,hf⟩,⟨a,b⟩,fun _ h ↦ (sub h).2.1,by rintro _ ⟨i,rfl⟩; exact mem i⟩

variable {X : Set U} {Y : Set E} {x y z : U}

theorem deepDiskOrApexGrid_aux_rev (w : G.reaches X Y x y) : G.reaches X Y y x := by
  refine ⟨w.2.1,w.1,?_⟩
  have r := w.2.2
  clear w
  induction r with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨a,b,e,h,s⟩ := step
    exact ih.head ⟨b,a,e,h,s.symm⟩

theorem deepDiskOrApexGrid_aux_then (a : G.reaches X Y x y) (b : G.reaches X Y y z) :
    G.reaches X Y x z := ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩

end
end GroupOptimization.DeltaModularIP.Disk

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

section

open Set Shared
open Shared.Wall (Link Site)
open Shared.Tracks (col)

variable {H : Wall G r} {W : Wall G (h+1)}

def flatDividingSubwalls_aux_map (r h : ℕ) :=
  {f : Point (h+1) → Point r // ∃ a b : ℕ, Even a ∧ Even b ∧ a+2*(h+1) ≤ 2*r ∧
    b+h+1 ≤ r ∧ ∀ p, (f p).val = (p.val.1+a,p.val.2+b)}

def flatDividingSubwalls_aux_edgeMap (f : flatDividingSubwalls_aux_map r h) (e : WallEdge (h+1)) : WallEdge r :=
  ⟨(f.val e.val.1, f.val e.val.2),by
    obtain ⟨a,b,ha,hb,_,_,g⟩ := f.property
    have ok := e.property
    simp only [g,Prod.ext_iff,Nat.odd_iff,Nat.even_iff] at ok ha hb ⊢
    omega⟩

end
end GroupOptimization.DeltaModularIP.Disk
end
