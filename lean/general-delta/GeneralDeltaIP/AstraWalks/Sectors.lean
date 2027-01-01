import GeneralDeltaIP.AstraWalks.RootDrum
import GeneralDeltaIP.AstraWalks.Subrectangle
import GeneralDeltaIP.AstraWalks.StandardBoxes

/-! # Choose an even start and avoid all marked tiles in both axes -/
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

open Tape
variable [Fintype V] {Y : Mosaic D (2*q) q} {L : Named f D}
  {M : Finset (Mosaic.Tag (2*q) q)}

variable {lo left : ℕ}


omit [Fintype V] in
theorem window {J : Type} (z : J → ℕ) (B : Finset J)
    (h : B.card < m) (hl : 2 ≤ l) (hs : 2*l+m*(n+1+2*l) ≤ q) :
    ∃ i, 2*l ≤ i ∧ i+n+l ≤ q ∧ i%2 = 0 ∧
      ∀ v ∈ B, z v+1 < i ∨ i+n < z v := by
  let block (j : Fin m) := l+j.val*(n+1+2*l)
  let U (j : Fin m) := {v | block j ≤ z v ∧ z v < block j+(n+1+2*l)}
  have ord {j k : Fin m} (d : j < k) : block j+(n+1+2*l) ≤ block k := by
    unfold block
    rw [add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ d) _
  have sep : Pairwise fun j k ↦ Disjoint (U j) (U k) := by
    intro j k a
    apply Set.disjoint_left.mpr
    intro v b c
    have := (lt_or_gt_of_ne a).imp ord ord
    unfold U at b c
    simp only [Set.mem_ofPred_eq] at b c
    omega
  obtain ⟨j,p⟩ := freeIndex sep h
  let i := block j+l
  have hi : l ≤ block j := Nat.le_add_right _ _
  have hj : block j + (n+1+2*l) ≤ l + m*(n+1+2*l) := by
    unfold block
    rw [add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) _
  refine ⟨i+i%2,by unfold i;omega,by unfold i; omega,by omega,?_⟩
  intro v m
  have : ¬ (block j ≤ z v ∧ z v < block j+(n+1+2*l)) := fun k ↦ p k m
  unfold i
  omega

structure SectorAt (q l r n lo left : ℕ) (M : Finset (Mosaic.Tag (2*q) q)) : Prop where
  first : l ≤ lo
  last : lo+r+l ≤ 2*q
  align : lo%2 = 0
  start : l ≤ left
  stop : left+n+l ≤ q
  marked : ∀ z ∈ M,
    (z.1.1.val+1 < lo ∨ lo+r < z.1.1.val) ∧
    (z.1.2.val+1 < left ∨ left+n < z.1.2.val)

omit [Fintype V] in
theorem choose_sector (h : M.card < m) (hl : 3 ≤ l)
    (hs : 2*l+m*max (r+1+2*l) (n+2*l) ≤ q) :
    ∃ lo left, SectorAt q l r n lo left M := by
  obtain ⟨lo,a,b,c,d⟩ := window (n := r) (q := q) (fun z ↦ z.1.1.val) M h (show 2 ≤ l by omega)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_left ..)) _).trans hs)
  have size : 2*l+m*(n+1+2*(l-1)) ≤ q := (Nat.add_le_add_left (Nat.mul_le_mul_left m
    (show n+1+2*(l-1) ≤ n+2*l by omega)) _).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left m (le_max_right ..)) _).trans hs)
  obtain ⟨left,x,y,z,w⟩ := window (n := n) (q := q-2) (fun z ↦ z.1.2.val) M h
    (show 2 ≤ l-1 by omega) (by omega)
  refine ⟨lo,left,by omega,by omega,c,?_,by omega,fun z o ↦ ⟨d _ o,w _ o⟩⟩
  omega

end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
