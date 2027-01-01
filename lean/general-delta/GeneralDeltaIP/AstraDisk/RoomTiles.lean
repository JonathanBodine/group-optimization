import GeneralDeltaChallenges.AstraDiskRoomTiles
import GeneralDeltaIP.RoomsExpand.Results

/-! # Ownership and connectivity of rectangular sets in a subdivided wall -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Tracks Wall Subdivision
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {r l u v w : ℕ} {W : Drawing a b H r}

def owned (W : Drawing a b H r) (X : Set (Site r)) := W.nodes '' (owner W.d ⁻¹' X)

lemma owned_mem {X : Set (Site r)} {u} : W.nodes u ∈ owned W X ↔ owner W.d u ∈ X := by
  constructor
  · rintro ⟨v,hv,eq⟩
    exact W.vertices eq ▸ hv
  exact fun hu ↦ ⟨u,hu,rfl⟩

lemma owned_disjoint (W : Drawing a b H r) {X Y : Set (Site r)} (h : Disjoint X Y) :
    Disjoint (owned W X) (owned W Y) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ hy
  exact disjoint_left.mp h hu (owned_mem.mp hy)

lemma owned_step (W : Drawing a b H r) {X Y : Set (Site r)} {i : Link r}
    (hu : lo r i ∈ X) (hv : hi r i ∈ Y) :
    ∃ x ∈ owned W X, ∃ y ∈ owned W Y, Adj a b H x y :=
  (Rooms.expand W).2 X Y ⟨_,hu,_,hv,i,mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

lemma rectangular (W : Drawing a b H r) (hl : 1 ≤ l) (wid : l+3 ≤ u) (hu : u ≤ 2*r)
    (hv : 1 ≤ v) (len : v ≤ w) (hw : w ≤ r) :
    Tied a b H (owned W (rect r l u v w)) :=
  liftTied W _ (rect r l u v w) (lo r ⁻¹' rect r l u v w) (image_subset_range _ _)
    (fun _ ↦ owned_mem) (fun _ _ ↦ owned_mem)
    (fun _ h _ ↦ h) (fun _ h ↦ Or.inl h)
    (Perimeter.rectTied r l u v w hl wid hu hv len hw)

lemma boxPoint {x y : ℕ} (hx : 2 ≤ x) (hx' : x < 2*r) (hy : 1 ≤ y) (hy' : y ≤ r) :
    ∃ s : Site r, col s = x ∧ row s = y := by
  apply (wallPoints r).2.1
  unfold Point
  split_ifs <;> omega

end GroupOptimization.GeneralDeltaIP.Astra.Disk
