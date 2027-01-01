import GeneralDeltaIP.Paper3.SubwallPair
import GeneralDeltaIP.PathRealize.Results
import GeneralDeltaIP.WallGraphExtract.Results

/-!
# A grid model in an arbitrary wall subdivision
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

theorem horizontal {p q : Site r} (x : p.val.1.val + 1 = q.val.1.val)
    (y : p.val.2.val = q.val.2.val) : Adj (lo r) (hi r) Set.univ p q := by
  let e : Edge (2*r) := .inl (⟨p.val.1.val,by omega⟩,p.val.2)
  have l : left e = p.val := rfl
  have h : right e = q.val := Prod.ext (Fin.ext x) (Fin.ext y)
  have good : Wall.edge r e := by
    rw [Wall.edge,l,h]
    exact ⟨p.property,q.property,fun eq ↦ by have := congrArg Fin.val eq; omega⟩
  exact ⟨⟨e,good⟩,Set.mem_univ _,Or.inl ⟨Subtype.ext l,Subtype.ext h⟩⟩

theorem vertical {p q : Site r} (x : p.val.1.val = q.val.1.val)
    (y : p.val.2.val + 1 = q.val.2.val) (odd : (p.val.1.val + p.val.2.val)%2 = 1) :
    Adj (lo r) (hi r) Set.univ p q := by
  let e : Edge (2*r) := .inr (p.val.1,⟨p.val.2.val,by omega⟩)
  have l : left e = p.val := rfl
  have h : right e = q.val := Prod.ext (Fin.ext x) (Fin.ext y)
  have good : Wall.edge r e := by
    rw [Wall.edge,l,h]
    exact ⟨p.property,q.property,fun _ ↦ odd⟩
  exact ⟨⟨e,good⟩,Set.mem_univ _,Or.inl ⟨Subtype.ext l,Subtype.ext h⟩⟩

def spot (fit : n + 3 ≤ r) (p : Vertex n) (k : Bool) : Site r :=
  ⟨(⟨2*p.1.val+2+(if k then 1 else 0),by split <;> omega⟩,
    ⟨p.2.val+2,by omega⟩),by simp [kept]; split_ifs <;> omega⟩

def pairSites (fit : n + 3 ≤ r) (p : Vertex n) : Set (Site r) := Set.range (spot fit p)

theorem wall_grid (fit : n + 3 ≤ r) :
    Model (lo r) (hi r) Set.univ (left : Edge n → Vertex n) right (pairSites fit) := by
  constructor
  · exact fun p ↦ ⟨_,false,rfl⟩
  · rintro p q _ ⟨i,rfl⟩ ⟨j,eq⟩
    have l := congrArg (fun z ↦ z.val.1.val) eq
    have h := congrArg (fun z ↦ z.val.2.val) eq
    simp [spot] at l h
    exact Prod.ext (Fin.ext (by split_ifs at l <;> omega)) (Fin.ext h.symm)
  · intro p g agree
    have eq : g (spot fit p false) = g (spot fit p true) :=
      agree _ ⟨false,rfl⟩ _ ⟨true,rfl⟩ (horizontal rfl rfl)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    cases i <;> cases j <;> simp [eq]
  rintro (⟨i,j⟩|⟨i,j⟩)
  · refine ⟨_,⟨true,rfl⟩,_,⟨false,rfl⟩,horizontal ?_ rfl⟩
    simp [spot,left,right]
    omega
  let k := decide (j.val % 2 = 0)
  refine ⟨_,⟨k,rfl⟩,_,⟨k,rfl⟩,vertical rfl ?_ ?_⟩
  · simp [spot,left,right]
  simp [spot,left,k]
  split <;> omega

theorem plain_grid (fit : n + 3 ≤ r) :
    HasMinor (graph (lo r) (hi r)) (Grid.gradient n) :=
  (Minor.refl.has.project Set.univ).trans (Diamond.minor (wall_grid fit))

theorem graph_tension (a b : E → V) : graph a b = tension (ZMod 2) a b := by
  unfold WallGraph.graph tension
  congr 1
  ext z i
  change z (a i) + z (b i) = z (b i) - z (a i)
  simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

theorem subdivision_minor [Fintype E] (a b : E → V) (d : E → ℕ) :
    HasMinor (graph (source a d) (target b d)) (graph a b) := by
  rw [graph_tension,graph_tension]
  let f : E → Steps d := fun i ↦ ⟨i,0⟩
  have inj : Injective f := fun _ _ eq ↦ congrArg Sigma.fst eq
  have hit : HasMinor (dual (paths (ZMod 2) a b d)) (dual (tension (ZMod 2) a b)) := by
    rw [pathDual]
    have g := (Minor.refl (U := copies (dual (tension (ZMod 2) a b))
      (Sigma.fst : Steps d → E))).has.read_inj inj
    rw [copies_comp] at g
    exact g.trans (by
      change HasMinor (copies _ id) _
      rw [copies_id]
      exact Minor.refl.has)
  simpa only [dual_dual,paths] using hit.dual

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
