import GeneralDeltaIP.AstraWalks.Stamps

/-! # Open a cylindrical wall along its wrap-around gaps -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

open LinkageWall RootedWall
namespace Drum

variable {U : WallSubdivision D q} {u v e j : Cell (2*q) q} {i k : Fin q}

open private incident_cases from GroupOptimization.EP.QuotientWallBridge

theorem gap (n : u.Next v) (e : u ≠ v) :
    (CylindricalWall q).Adj (outNail u.swap) (inNail v.swap) := by
  refine .inr ⟨?_,rfl,rfl⟩
  change (CylindricalGrid q).Adj u.swap v.swap
  rcases n with z|⟨z,t⟩|⟨z,t⟩
  · exact (e z).elim
  · refine .inr ⟨z,?_⟩
    dsimp only [Prod.swap]
    split at t <;> omega
  exact .inl ⟨t,by dsimp only [Prod.swap]; rw [z,Nat.mod_eq_of_lt v.1.isLt]⟩

private theorem frame (U : WallSubdivision D q) (u v : Cell (2*q) q) (n : u.Next v) :
    ∃ P : DirPath D,
      P.start = (if u = v then U.branch (inNail u.swap) else U.branch (outNail u.swap)) ∧
      P.finish = (if u = v then U.branch (outNail v.swap) else U.branch (inNail v.swap)) ∧
      (∀ x y, P.toDirWalk.HasArc x y → wallArc U x y) ∧
      (∀ x, x ∈ P.verts → wallState U x) ∧
      ∀ x, Occupies P (u = v) x → Stamp U u v x := by
  by_cases e : u = v
  · subst v
    simp only [↓reduceIte]
    by_cases b : 0 < u.2.val ∧ u.2.val + 1 < q
    · have h : (CylindricalWall q).Adj (inNail u.swap) (outNail u.swap) :=
        .inl ⟨rfl,by simp [inNail,outNail,lastHalf,b]⟩
      refine ⟨U.arcPath h,(U.endpoints h).1,(U.endpoints h).2,fun _ _ m ↦ ⟨_,_,h,m⟩,
        fun _ m ↦ ⟨_,_,h,m⟩,?_⟩
      intro x m
      rcases incident_cases U h m.1 with l|r|k
      · exact .inl ⟨_,rfl,rfl,l⟩
      · exact .inl ⟨_,rfl,rfl,r⟩
      exact .inr ⟨_,_,rfl,rfl,h,k⟩
    have z : inNail u.swap = outNail u.swap := by
      unfold inNail outNail
      congr 1
      ext
      simp [lastHalf,b]
    let x := U.branch (inNail u.swap)
    let P : DirPath D := ⟨⟨[x],by simp,by simp⟩,by simp⟩
    have m : Stamp U u u x := .inl ⟨_,rfl,rfl,rfl⟩
    refine ⟨P,rfl,congrArg U.branch z,?_,?_,?_⟩
    · intro a b h
      simp [DirWalk.HasArc,P] at h
    · intro y h
      have : y = x := List.mem_singleton.mp h
      exact this.symm ▸ m.used
    intro y h
    have : y = x := List.mem_singleton.mp h.1
    exact this.symm ▸ m
  have h := gap n e
  refine ⟨U.arcPath h,by rw [ite_eq_right e]; exact (U.endpoints h).1,
    by rw [ite_eq_right e]; exact (U.endpoints h).2,fun _ _ m ↦ ⟨_,_,h,m⟩,
    fun _ m ↦ ⟨_,_,h,m⟩,?_⟩
  intro x m
  obtain ⟨a,d⟩ := m.2.resolve_left e
  rw [(U.endpoints h).1] at a
  rw [(U.endpoints h).2] at d
  exact .inr ⟨_,_,rfl,rfl,h,((incident_cases U h m.1).resolve_left a).resolve_left d⟩

structure Rolled (U : WallSubdivision D q) (Y : Mosaic D (2*q) q) : Prop where
  sheet : ∀ x, wallState U x → ¬wallState U (mate x)
  arc : ∀ {x y}, Y.Arc x y → wallArc U x y
  stamp : ∀ {a d x}, Y.On a d x → Stamp U a d x

theorem unroll (U : WallSubdivision D q) (sheet : ∀ x, wallState U x → ¬wallState U (mate x)) :
    ∃ Y, Rolled U Y := by
  choose P t b a s p using frame U
  refine ⟨⟨fun i ↦ U.branch (inNail i.swap),fun i ↦ U.branch (outNail i.swap),
    P,t,b,?_,?_⟩,sheet,?_,?_⟩
  · exact fun _ _ h _ _ k x i j ↦ sheet x (s _ _ h _ i) (s _ _ k _ j)
  · exact fun _ _ h _ _ k x i j ↦ (p _ _ h _ i).unique (p _ _ k _ j)
  · rintro _ _ ⟨_,_,h,m⟩
    exact a _ _ h _ _ m
  rintro _ _ _ ⟨h,m⟩
  exact p _ _ h _ m

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
