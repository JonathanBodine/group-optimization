import GeneralDeltaIP.AstraDisk.Survivors

/-! # A rectangle of surviving labels inside the regular patch -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction

variable {E I F H : Type} {p a b n r x y h t : ℕ}
    {D : Link r → ℕ} {T : Relations.Rel F (Tracks.Mark D)} {q : F → H}
    {o : Site r} {X Y : Set (Site r)}

open WallRegion Fringe

lemma trim (size : 2*t+40 ≤ n) (wide : x+n ≤ 2*r+1) (high : y+n ≤ r+1) (o : Site r) :
    ∃ i j, room r i j t ∧ o ∉ square r i j t ∧ square r i j t ⊆ square r x y n := by
  let i := if col o < x+10+t then x+10+t else x+10
  refine ⟨i,y+10,?_,?_,?_⟩
  · unfold room i
    split <;> omega
  · simp only [square,Set.mem_ofPred_eq,i]
    split <;> omega
  intro p h
  simp only [square,Set.mem_ofPred_eq,i] at h ⊢
  split at * <;> omega

lemma regularSub [Fintype F] (sub : Y ⊆ X)
    (reg : Regular (project (wallSpace D T) (region D T q X))) :
    Regular (project (wallSpace D T) (region D T q Y)) := by
  have inc : region D T q Y ⊆ region D T q X := by
    rintro _ (⟨i,⟨P,hP,active⟩,rfl⟩|⟨i,hi,rfl⟩)
    · exact .inl ⟨i,⟨P,sub hP,active⟩,rfl⟩
    exact .inr ⟨_,sub hi,rfl⟩
  have h := Replication.regular (Set.inclusion inc) reg
  change Regular (copies (copies (wallSpace D T) Subtype.val) (Set.inclusion inc)) at h
  rw [copies_comp] at h
  exact h

set_option maxHeartbeats 400000 in
lemma fit [Fintype H] [Fintype F] [Fintype E] {U : Space E} {j : E → F ⊕ Steps D}
    {p : Site (12*t) → Site r} {l : Link (12*t) → Link r}
    (high : a+20 ≤ t) (pl : Fit r x y t X p l) (faith : Faithful T)
    (even : EvenMarks T) (parts : Supports T q) (out : o ∉ X)
    (patch : PortCut.Patch D T q X o a) (retain : Survives D j X)
    (dist : distance U (copies (wallSpace D T) j) ≤ b)
    (reg : Regular (project (wallSpace D T) (region D T q X))) :
    (∃ i, Brick.Covered U (rectangle D T q x y t l) i (edgeFringe D T q x y t l) (b+1)) ∧
      Regular (rectangle D T q x y t l) := by
  obtain ⟨pl,middle,sites⟩ := pl
  have inner : PortCut.Patch D T q (middleBox r x y t) o a := by
    rintro k ⟨P,hP,active⟩
    exact patch k ⟨P,middle hP,active⟩
  obtain ⟨c,rim⟩ := boundary r x y t a D p l T q o high pl (fun h ↦ out (middle h)) inner
  obtain ⟨Z,_,cost,eq,safe⟩ := oneEdit _ _ T q _ _ _ _ _ c faith even parts rim
  refine ⟨?_,regularOn r x y t D p l T q X pl middle sites reg⟩
  have sub : strip D T q x y t l ⊆ Set.range j := by
    rintro _ (⟨i,_,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact retain.2.1 (Set.mem_range_self i)
    exact retain.2.2 ⟨step D l i,sites ⟨_,(pl.left i.1).symm⟩,rfl⟩
  have price : distance (copies (wallSpace D T) j) (copies Z j) ≤ 1 :=
    (distance_map_le (wallSpace D T) Z (read (ZMod 2) j)).trans cost
  change project Z (strip D T q x y t l) = project (wallSpace D T) (strip D T q x y t l) at eq
  unfold rectangle
  rw [← eq]
  exact cover (U:=U) (Z:=Z) (B:=Sum.inr '' WallRegion.fringe D t l) (b:=b+1) retain.1 sub (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right)
    safe ((distance_triangle _ _ _).trans (Nat.add_le_add dist price))

end Extraction

end GroupOptimization.GeneralDeltaIP.Astra.Disk
