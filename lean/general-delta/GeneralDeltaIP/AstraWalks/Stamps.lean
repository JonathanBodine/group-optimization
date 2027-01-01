import GeneralDeltaChallenges.AstraWalksSector
import GeneralDeltaIP.AstraWalks.Crawl
import GroupOptimization.EP.QuotientWallBridge

/-! # Tracking cells and ring membership in a wall subdivision -/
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


open private incident_cases path_frame from GroupOptimization.EP.QuotientWallBridge

def Stamp (U : WallSubdivision D q) (u v : Cell (2*q) q) (x : State V) :=
  (∃ a : WallVert q, a.1 = u.swap ∧ a.1 = v.swap ∧ x = U.branch a) ∨
  (∃ a d : WallVert q, a.1 = u.swap ∧ d.1 = v.swap ∧
    ∃ h : (CylindricalWall q).Adj a d, x ∈ (U.arcPath h).verts.tail.dropLast)

theorem Stamp.unique (p : Stamp U u v x) (g : Stamp U e j x) : u = e ∧ v = j := by
  rcases p with ⟨a,b,c,rfl⟩|⟨a,d,b,c,h,m⟩ <;>
    rcases g with ⟨n,l,r,k⟩|⟨n,o,l,r,t,z⟩
  · obtain rfl := U.branch.injective k
    exact ⟨Prod.swap_injective (b.symm.trans l),Prod.swap_injective (c.symm.trans r)⟩
  · exact (U.avoidsBranch t a z).elim
  · subst x; exact (U.avoidsBranch h n m).elim
  · have eq : (a,d) = (n,o) := by
      by_contra ne
      exact U.disjointInteriors h t ne m z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨Prod.swap_injective (b.symm.trans l),Prod.swap_injective (c.symm.trans r)⟩

theorem in_ring (U : WallSubdivision D q) (p : Fin q × Fin (2*q)) :
    U.branch (inNail p) ∈ ringVertices U p.1 ∧ U.branch (outNail p) ∈ ringVertices U p.1 := by
  let t : Fin q × Fin (2*q) := (p.1,⟨(p.2.val+1)%(2*q),Nat.mod_lt _ (by have := p.1.isLt; omega)⟩)
  have gap : (CylindricalWall q).Adj (outNail p) (inNail t) :=
    .inr ⟨.inl ⟨rfl,rfl⟩,rfl,rfl⟩
  have m : U.branch (outNail p) ∈ ringVertices U p.1 :=
    ⟨_,_,gap,rfl,rfl,by rw [← (U.endpoints gap).1]; exact List.head_mem _⟩
  refine ⟨?_,m⟩
  by_cases b : 0 < p.1.val ∧ p.1.val + 1 < q
  · have h : (CylindricalWall q).Adj (inNail p) (outNail p) :=
      .inl ⟨rfl,by simp [inNail,outNail,lastHalf,b]⟩
    exact ⟨_,_,h,rfl,rfl,by rw [← (U.endpoints h).1]; exact List.head_mem _⟩
  have z : inNail p = outNail p := by
    unfold inNail outNail
    congr 1
    ext
    simp [lastHalf,b]
  rwa [z]

theorem Stamp.ring (m : Stamp U u v x) (a : u.2 = i) (d : v.2 = i) :
    x ∈ ringVertices U i := by
  rcases m with ⟨⟨p,k⟩,r,_,rfl⟩|⟨e,j,r,s,h,m⟩
  · have eq : p.1 = i := (congrArg Prod.fst r).trans a
    rw [← eq]
    have z : k = 0 ∨ k = Fin.last (lastHalf p.1) := by
      have h : lastHalf p.1 ≤ 1 := by unfold lastHalf; split <;> omega
      simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last]
      omega
    rcases z with rfl|rfl
    · exact (in_ring U p).1
    exact (in_ring U p).2
  exact ⟨_,_,h,(congrArg Prod.fst r).trans a,(congrArg Prod.fst s).trans d,
    List.mem_of_mem_tail (List.dropLast_subset _ m)⟩

theorem stamped (m : x ∈ ringVertices U i) : ∃ u v, Stamp U u v x ∧ u.2 = i ∧ v.2 = i := by
  obtain ⟨a,d,h,b,c,m⟩ := m
  rcases incident_cases U h m with rfl|rfl|e
  · exact ⟨a.1.swap,a.1.swap,.inl ⟨a,rfl,rfl,rfl⟩,b,b⟩
  · exact ⟨d.1.swap,d.1.swap,.inl ⟨d,rfl,rfl,rfl⟩,c,c⟩
  exact ⟨a.1.swap,d.1.swap,.inr ⟨a,d,rfl,rfl,h,e⟩,b,c⟩

theorem Stamp.used (m : Stamp U u v x) : wallState U x := by
  rcases m with b|⟨_,_,_,_,h,m⟩
  · have q : u = v := by
      obtain ⟨_,e,k,_⟩ := b
      exact Prod.swap_injective (e.symm.trans k)
    obtain ⟨_,_,h,_,_,e⟩ := Stamp.ring (.inl b) rfl (congrArg Prod.snd q.symm)
    exact ⟨_,_,h,e⟩
  exact ⟨_,_,h,List.mem_of_mem_tail (List.dropLast_subset _ m)⟩

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
