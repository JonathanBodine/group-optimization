import GeneralDeltaIP.PanelEdges.Results
import GeneralDeltaIP.MeshTravel.Results

/-! # Travel on a spare column and within an unprotected strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem Mesh.foot_mem (M : Mesh f h w) (pos : 2 ≤ h) (v : Fin w) (d : Bool) :
    (M.foot pos v d).1 ∈ M.line v := by
  cases d
  · exact ⟨⟨0,by omega⟩, M.mem _⟩
  exact ⟨⟨h-1,by omega⟩, M.mem _⟩

theorem Mesh.getThrough (M : Mesh f h w) (pos : 2 ≤ h) {v : Fin w}
    (free : M.line v ⊆ A) (d : Bool) :
    M.foot pos v d ≠ mate (M.foot pos v (!d)) ∧
    Connect f A (mate (M.foot pos v (!d))) (M.foot pos v d) := by
  let i : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨h-1,by omega⟩
  have hi : i < j := by change 0 < h-1; omega
  have diff : (M.root (i,v)).1 ≠ (M.root (j,v)).1 := fun eq ↦
    hi.ne (congrArg Prod.fst (M.injective eq))
  have step : Connect f A (M.root (i,v)) (M.root (j,v)) :=
    ⟨free ⟨i,M.mem _⟩,M.down hi.le (fun r _ _ _ hz ↦ free ⟨r,hz⟩)⟩
  cases d
  · exact ⟨fun eq ↦ diff (show (M.foot pos v false).1 = (mate (M.foot pos v true)).1 from congrArg Prod.fst eq),step.flip⟩
  change M.root (j,v) ≠ mate (mate (M.root (i,v))) ∧
    Connect f A (mate (mate (M.root (i,v)))) (M.root (j,v))
  rw [mate_twice]
  exact ⟨fun eq ↦ diff (congrArg Prod.fst eq.symm),step⟩

namespace Panel

theorem channel (P : Panel h w m n) (M : Mesh f h w) (j : Fin n) :
    M.line (P.atCol j) ⊆ P.strip M := by
  rintro x ⟨r,hx⟩
  exact ⟨r,j,hx⟩

theorem off_strip (P : Panel h w m n) (M : Mesh f h w) (late : P.left + n ≤ v.val) :
    Disjoint (M.line v) (P.strip M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hz⟩ ⟨r,j,hz'⟩
  have eq : v = P.atCol j := congrArg Prod.snd (M.separate hz hz')
  rw [eq] at late
  simp only [atCol] at late
  omega

theorem strip_gap (P Q : Panel h w m n) (M : Mesh f h w)
    (gap : P.left + n ≤ Q.left) : Disjoint (P.strip M) (Q.strip M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,u,hz⟩ ⟨r,v,hz'⟩
  have eq : P.atCol u = Q.atCol v := congrArg Prod.snd (M.separate hz hz')
  have := congrArg Fin.val eq
  simp only [atCol] at this
  omega

theorem within (P : Panel h w m n) (M : Mesh f h w) :
    P.room M ⊆ P.strip M := (P.in_zone M).trans (P.in_strip M)

theorem toLower (P : Panel h w m n) (M : Mesh f h w) (a : Fin m × Fin n) :
    Connect f (P.strip M) (M.root (P.index a)) (M.root (P.index (P.lower,a.2))) := by
  have le : P.atRow a.1 ≤ P.atRow P.lower := by
    simp only [atRow,lower,Fin.mk_le_mk]
    omega
  exact ⟨P.in_strip M (P.root_in M a), M.down le (fun i _ _ _ hz ↦ ⟨i,a.2,hz⟩)⟩

theorem fromUpper (P : Panel h w m n) (M : Mesh f h w) (a : Fin m × Fin n) :
    Connect f (P.strip M) (M.root (P.index (P.upper,a.2))) (M.root (P.index a)) := by
  have le : P.atRow P.upper ≤ P.atRow a.1 := by
    simp [atRow,upper]
  exact ⟨P.in_strip M (P.root_in M _), M.down le (fun i _ _ _ hz ↦ ⟨i,a.2,hz⟩)⟩

end Panel

end GroupOptimization.GeneralDeltaIP.Flow
