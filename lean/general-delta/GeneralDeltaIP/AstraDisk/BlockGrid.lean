import GeneralDeltaIP.AstraDisk.BoxTools

/-! # The unshifted 200 by 100 partition -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

def west (i : Grid.Vertex n) := 200*i.1.val + 1
def east (r : ℕ) (i : Grid.Vertex n) := if i.1.val = n then 2*r else 200*(i.1.val+1)
def south (i : Grid.Vertex n) := 100*i.2.val + 1
def north (r : ℕ) (i : Grid.Vertex n) := if i.2.val = n then r else 100*(i.2.val+1)

def cell (r : ℕ) (i : Grid.Vertex n) := rect r (west i) (east r i) (south i) (north r i)
def label (n : ℕ) (P : Site r) : Grid.Vertex n :=
  (⟨min ((col P-1)/200) n,by omega⟩,⟨min ((row P-1)/100) n,by omega⟩)

def Proper (r n : ℕ) := 1 ≤ n ∧ 100*(n+1) ≤ r ∧ r < 100*(n+2)

lemma Proper.coord (h : Proper r n) (i : Grid.Vertex n) :
    1 ≤ west i ∧ west i+199 ≤ east r i ∧ east r i ≤ 2*r ∧ east r i < west i+400 ∧
    1 ≤ south i ∧ south i+99 ≤ north r i ∧ north r i ≤ r ∧ north r i < south i+200 := by
  unfold Proper at h
  unfold west east south north
  split_ifs <;> omega

lemma Proper.location (h : Proper r n) (P : Site r) (i : Grid.Vertex n) :
    P ∈ cell r i ↔ label n P = i := by
  have := (wallPoints r).1 P
  unfold Point at this
  unfold Proper at h
  simp only [cell,rect,Perimeter.box,mem_ofPred_eq,west,east,south,north,
    label,Prod.ext_iff,Fin.ext_iff]
  split_ifs <;> omega

lemma Proper.contains (h : Proper r n) (P : Site r) : P ∈ cell r (label n P) :=
  (h.location P _).mpr rfl

lemma Proper.tied (h : Proper r n) (i : Grid.Vertex n) : joined (cell r i) := by
  have := h.coord i
  apply Perimeter.rectTied <;> omega

lemma Proper.nonempty (h : Proper r n) (i : Grid.Vertex n) : (cell r i).Nonempty := by
  have := h.coord i
  obtain ⟨P,hp,k⟩ := wallPoint (x := west i+1) (y := south i)
    (r := r) (by omega) (by omega) (by omega) (by omega) (.inl ⟨by omega,by omega⟩)
  exact ⟨P,by simp only [cell,rect,Perimeter.box,mem_ofPred_eq]; omega⟩

def across (i j : Grid.Vertex n) := i.1.val+1 = j.1.val ∧ i.2 = j.2
def above (i j : Grid.Vertex n) := i.1 = j.1 ∧ i.2.val+1 = j.2.val
def near (i j : Grid.Vertex n) := across i j ∨ above i j ∨ across j i ∨ above j i

lemma near.rev (h : near i j) : near j i := by unfold near at *; tauto

lemma across.ends (h : across i j) (r : ℕ) :
    east r i + 1 = west j ∧ south i = south j ∧ north r i = north r j := by
  obtain ⟨h,e⟩ := h
  refine ⟨?_,by simp [south,e],by simp [north,e]⟩
  unfold east west; split <;> omega

lemma above.ends (h : above i j) (r : ℕ) :
    north r i + 1 = south j ∧ west i = west j ∧ east r i = east r j := by
  obtain ⟨e,h⟩ := h
  refine ⟨?_,by simp [west,e],by simp [east,e]⟩
  unfold north south; split <;> omega

lemma near.close (h : near i j) : within 1 i.1.val i.2.val j.1.val j.2.val := by
  simp only [near,across,above,Fin.ext_iff] at h
  unfold within Tracks.close
  omega

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
