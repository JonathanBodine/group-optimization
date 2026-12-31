import GeneralDeltaIP.WallRegionInside.Results
import GeneralDeltaIP.WallRegionShared.Results
import GeneralDeltaIP.WallRegionRestrict.Results

/-! # Verifying the fringe hypothesis in the translated rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

theorem boundary : Boundary := by
  intro F H r x y t k D p l T q o size pl out patch
  obtain ⟨c,all⟩ := shared r x y t D p l (by omega) pl
  obtain ⟨_,_,left,right,_⟩ := restrict r _ x y D p l pl
  refine ⟨c,?_,?_,?_,?_⟩
  · rintro e ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  · rintro e ⟨i,rfl⟩
    exact ⟨⟨_,(left i).symm⟩,_,(right i).symm⟩
  · rintro h ⟨P,hP,w,a,active⟩ v ne use
    have wn : w ≠ .inl o := by
      rintro rfl
      change o = P at a
      exact out (a.symm ▸ hP)
    have near := patch h ⟨P,hP,w,a,active⟩ P (owner D v) ⟨w,wn,a,active⟩ ⟨v,ne,rfl,use⟩
    exact inside r x y t k D p l size pl P hP v near
  intro u hu
  constructor
  · intro e he
    obtain ⟨lo',hi'⟩ := omitted r x y t D p l (by omega) pl e he
    exact ⟨fun h ↦ all u hu _ h lo',fun h ↦ all u hu _ h hi'⟩
  intro h miss v mem _ active
  exact all u hu _ mem (fun hv ↦ miss ⟨_,hv,v,rfl,active⟩)

end GroupOptimization.GeneralDeltaIP.WallRegion
