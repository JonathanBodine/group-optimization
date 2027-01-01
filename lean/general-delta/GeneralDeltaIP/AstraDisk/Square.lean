import GeneralDeltaIP.AstraDisk.SquareNest

/-! # D.23. Square cycles -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

namespace TileRegions
variable {Q F : Tile m → Set Sphere} (h : TileRegions H t p J B Q F)
    (g : NodePicture H t p J)
include h g

lemma steps (exp : s.expands 2 d) (u : p x ∈ closure (F s)) (v : p y ∉ closure (F d))
    (xz : closeNodes H t x z) (zy : closeNodes H t z y) : False := by
  obtain ⟨f,l,r⟩ := Tile.middle exp
  have m := (h.loop f).advance g (h.inside f) (h.nested l u) xz
  exact v ((h.loop d).advance g (h.inside d) (h.nested r m) zy)

lemma hulls (exp : s.expands 2 d) (div : Divides a b' H C t)
    (u : p '' X ⊆ closure (F s)) (v : p '' Y ⊆ (closure (F d))ᶜ) :
    Disjoint (WallGraph.vertices a b' (hullEdges H t X))
      (WallGraph.vertices a b' (hullEdges H t Y)) := by
  apply Set.disjoint_left.mpr
  intro z l r
  obtain ⟨x,hx,y,hy,w,xw,wy⟩ := div.nearby X Y ⟨z,l,r⟩
  exact h.steps g exp (u ⟨x,hx,rfl⟩) (v ⟨y,hy,rfl⟩) xw wy

end TileRegions

theorem squareCycles : SquareCycles := by
  intro E V _ a b' H C t div p J g m B b Q loops
  choose F side inside outside using fun s ↦ (loops s).separate g b
  have h : TileRegions H t p J B Q F := ⟨loops,side,inside,outside⟩
  refine ⟨F,fun s ↦ ⟨side s,inside s,outside s,fun _ ↦ h.nested,
    fun _ n ↦ Set.disjoint_left.mpr (fun _ x ↦ h.apart n x),
    (loops s).flap g (side s),(loops s).path g (side s) div b (outside s),?_⟩⟩
  intro d exp
  refine ⟨fun _ _ _ u v ↦ h.steps g exp u v,fun _ _ ↦ h.hulls g exp div,?_,
    fun _ ↦ h.apart,fun _ sub ↦ h.off (Tile.far exp sub)⟩
  rintro i n _ ⟨x,u,rfl⟩
  exact outside d (nodeTrace.node
    (branches.inc (show i ∈ d.cellsᶜ from n) u) (b.live i u))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
