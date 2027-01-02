import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

abbrev drawingTheNodeGraph_aux_arm (R : RuralCompass α β ι) :=
  {e : ι × ↥R.nodes // e.2.val ∈ R.nd e.1}

def drawingTheNodeGraph_aux_inc (R : RuralCompass α β ι) :
    PlaneWall.Graph (ι ⊕ ↥R.nodes) (drawingTheNodeGraph_aux_arm R) :=
  fun e b ↦ if b then .inr e.val.2 else .inl e.val.1

section

variable {R : RuralCompass α β ι}

local notation "Arm" => drawingTheNodeGraph_aux_arm R
local notation "Inc" => drawingTheNodeGraph_aux_inc R

variable {v : ι ⊕ ↥R.nodes → ℂ} {P : drawingTheNodeGraph_aux_arm R → PlaneWall.PolygonalPath}

-- A bend is copied once per route using its arm. At a node we also allow
-- a stationary copy, so that deleting a one-node flap keeps its node.
structure drawingTheNodeGraph_aux_token (R : RuralCompass α β ι)
    (P : drawingTheNodeGraph_aux_arm R → PlaneWall.PolygonalPath) where
  a : drawingTheNodeGraph_aux_arm R
  u : ↥R.nodes
  mem : u.val ∈ R.nd a.val.1
  k : ℕ
  le : k ≤ (P a).n
  ne : k < (P a).n → a.val.2 ≠ u

local notation "Tok" => drawingTheNodeGraph_aux_token R P

def drawingTheNodeGraph_aux_base (t : Tok) := (P t.a).w t.k

def drawingTheNodeGraph_aux_route (t : Tok) : NodeEdge α ι :=
  (t.a.val.1, s(t.a.val.2.val,t.u.val))

def drawingTheNodeGraph_aux_next (t w : Tok) : Prop :=
  t.a = w.a ∧ t.u = w.u ∧ t.k+1 = w.k

def drawingTheNodeGraph_aux_relation (t w : Tok) : Prop :=
  drawingTheNodeGraph_aux_next t w ∨ drawingTheNodeGraph_aux_next w t

def drawingTheNodeGraph_aux_inner (t : Tok) := t.k < (P t.a).n

local notation "basePt" => drawingTheNodeGraph_aux_base (P := P)
local notation "routeOf" => drawingTheNodeGraph_aux_route (P := P)
local notation "stepTo" => drawingTheNodeGraph_aux_next (P := P)
local notation "tAdj" => drawingTheNodeGraph_aux_relation (P := P)
local notation "moving" => drawingTheNodeGraph_aux_inner (P := P)

def drawingTheNodeGraph_aux_tag (t y : Tok) : α :=
  if t.k < y.k then y.a.val.2.val else y.u.val

local notation "armTag" => drawingTheNodeGraph_aux_tag (P := P)

lemma drawingTheNodeGraph_aux_trans {X : Type} [TopologicalSpace X] {a b c : X}
    {g : Path a b} {h : Path b c} (ig : Function.Injective g) (ih : Function.Injective h)
    (meet : ∀ z ∈ Set.range g ∩ Set.range h, z = b) : Function.Injective (g.trans h) := by
  intro s t eq
  have cross (s t) (e : g s = h t) : (t : ℝ) = 0 :=
    congrArg Subtype.val (ih ((e.symm.trans (meet _ ⟨⟨_,rfl⟩,_,e.symm⟩)).trans h.source.symm))
  rw [Path.trans_apply,Path.trans_apply] at eq
  apply Subtype.ext
  split_ifs at eq with l k
  · have r := congrArg Subtype.val (ig eq)
    dsimp at r
    linarith
  · have r := cross _ _ eq
    dsimp at r
    linarith
  · have r := cross _ _ eq.symm
    dsimp at r
    linarith
  have r := congrArg Subtype.val (ih eq)
  dsimp at r
  linarith

end
end GroupOptimization.DeltaModularIP
end
