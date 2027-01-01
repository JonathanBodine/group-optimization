import GeneralDeltaIP.Paper3.SparseTrim

/-!
# A square grid contracts to the wall with specified protected cells
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}

open Grid (Vertex)
open Interior (left right)
open Finset
open BoxGrid (Bridge Tied Distinct)
open Wall (Site Link lo hi kept)
open Tracks (col row Mark owner inside)
open Perimeter (spacing stripWidth usable ratio)
open Subdivision (source target Steps)


def plain (r : ℕ) : Link r → ℕ := fun _ ↦ 0

abbrev Point (r : ℕ) := Mark (plain r)
abbrev west (r : ℕ) := source (lo r) (plain r)
abbrev east (r : ℕ) := target (hi r) (plain r)

theorem simpleGrid :
    Distinct (left : Grid.Edge n → Vertex n) right := by
  constructor
  · rintro (⟨x,y⟩|⟨x,y⟩) <;> simp [left,right,Fin.ext_iff]
  intro e f h
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨u,v⟩|⟨u,v⟩ <;>
    simp [left,right,Fin.ext_iff] at h ⊢ <;> omega

theorem plainEnd (e : Steps (plain r)) :
    west r e = .inl (lo r e.1) ∧ east r e = .inl (hi r e.1) := by
  obtain ⟨i,j⟩ := e
  change Fin 1 at j
  have : j = 0 := Subsingleton.elim _ _
  subst j
  exact ⟨rfl,rfl⟩

theorem embedded : Distinct (west r) (east r) := by
  constructor
  · intro e h
    rw [(plainEnd e).1,(plainEnd e).2] at h
    exact simpleGrid.1 e.1.val (congrArg Subtype.val (Sum.inl.inj h))
  intro e f h
  rw [(plainEnd e).1,(plainEnd e).2,(plainEnd f).1,(plainEnd f).2] at h
  have eq : e.1 = f.1 := by
    apply Subtype.ext
    apply simpleGrid.2
    rcases h with ⟨s,t⟩|⟨s,t⟩
    · exact .inl ⟨congrArg Subtype.val (Sum.inl.inj s),congrArg Subtype.val (Sum.inl.inj t)⟩
    exact .inr ⟨congrArg Subtype.val (Sum.inl.inj s),congrArg Subtype.val (Sum.inl.inj t)⟩
  rcases e with ⟨i,x⟩
  rcases f with ⟨j,y⟩
  change i = j at eq
  subst j
  rw [show x = y from @Subsingleton.elim (Fin 1) inferInstance x y]

namespace Tiles
variable {S : Set (Vertex n)} (D : Tiles n r m S)

def projectWall (size : 3 ≤ r) (p : Vertex n) : Point r := .inl (Tile.trim size (D.tile p))

theorem reach (size : 3 ≤ r) (v : Site r) :
    ∃ p, D.tile p = Tile.ofSite v ∧ D.projectWall size p = .inl v := by
  obtain ⟨p,hp⟩ := D.onto (Tile.ofSite v)
  exact ⟨p,hp,by rw [projectWall,hp,Tile.trim_ofSite]⟩

theorem joined (size : 3 ≤ r) (v : Site r) :
    Tied (left : Grid.Edge n → Vertex n) right (D.projectWall size ⁻¹' {Sum.inl v}) := by
  let S := D.projectWall size ⁻¹' {Sum.inl v}
  intro w steady
  have same (u : Tile r) (hu : Tile.trim size u = v) :
      ∀ a, D.tile a = u → ∀ b, D.tile b = u → w a = w b := by
    apply D.tied u w
    intro e ha hb
    exact steady e (show D.projectWall size (left e) = .inl v by
      rw [projectWall,show D.tile (left e) = u from ha,hu])
      (show D.projectWall size (right e) = .inl v by
        rw [projectWall,show D.tile (right e) = u from hb,hu])
  obtain ⟨p,hp,_⟩ := D.reach size v
  have one (u) (hu : u ∈ S) : w u = w p := by
    have eq : Tile.trim size (D.tile u) = v := Sum.inl.inj hu
    have endTile := Tile.trim_ofSite size v
    have step := Tile.step size (D.tile u)
    dsimp only at step
    rw [eq] at step
    rcases step with h|h|h
    · exact same _ endTile u h p hp
    · obtain ⟨e,l,r⟩ := D.cross h
      have link := steady e
        (show D.projectWall size (left e) = .inl v by rw [projectWall,l,eq])
        (show D.projectWall size (right e) = .inl v by rw [projectWall,r,endTile])
      exact (same _ eq u rfl _ l).trans (link.trans (same _ endTile _ r p hp))
    obtain ⟨e,l,r⟩ := D.cross h
    have link := steady e
      (show D.projectWall size (left e) = .inl v by rw [projectWall,l,endTile])
      (show D.projectWall size (right e) = .inl v by rw [projectWall,r,eq])
    exact (same _ eq u rfl _ r).trans (link.symm.trans (same _ endTile _ l p hp))
  exact fun u hu v hv ↦ (one u hu).trans (one v hv).symm

theorem model (size : 3 ≤ r) :
    Switch.Model left right (west r) (east r) (D.projectWall size) := by
  refine ⟨?_,?_,embedded,?_⟩
  · rintro (v|⟨e,i⟩)
    · obtain ⟨p,_,hp⟩ := D.reach size v
      exact ⟨p,hp⟩
    exact i.elim0
  · rintro (v|⟨e,i⟩)
    · exact D.joined size v
    exact i.elim0
  intro e
  rw [(plainEnd e).1,(plainEnd e).2]
  obtain ⟨i,l,r⟩ := D.cross (Tile.neighbors e.1)
  refine ⟨i,.inl ⟨?_,?_⟩⟩
  · change D.projectWall size (left i) = .inl _
    rw [projectWall,l,Tile.trim_ofSite]
  change D.projectWall size (right i) = .inl _
  rw [projectWall,r,Tile.trim_ofSite]

end Tiles

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
