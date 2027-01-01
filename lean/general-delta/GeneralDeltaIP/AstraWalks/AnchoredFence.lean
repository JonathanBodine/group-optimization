import GeneralDeltaIP.AstraWalks.AnchorSizes
import GeneralDeltaIP.AstraWalks.AnchoringResult
import GeneralDeltaIP.AstraWalks.Sector

/-! # J.7. Anchored fence alternative -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


theorem restrict [AddCommGroup G] (fam : Family f γ Ω n) (h : s ≤ n) :
    Family f γ Ω s :=
  ⟨fun X a ↦ fam.component X (a.trans h),fun X a ↦ fam.stable X (a.trans h),
    fun X a ↦ fam.full X (a.trans h)⟩

theorem viaWall [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (b : ℕ) (hg : 2 ≤ Fintype.card G) (fam : Family f γ Ω n)
    (hs : orderSize (Fintype.card G) b ≤ n)
    (found : Found f Ω (orderSize (Fintype.card G) b) (AnchorSize.Q (Fintype.card G) b)) :
    Productive f γ Ω (boxCount (Fintype.card G) b) (marginSize (Fintype.card G) b)
      (budget (Fintype.card G) (faults b)) (faults b) := by
  let g := Fintype.card G
  obtain ⟨D,N,W,sheet,root⟩ := found
  obtain ⟨a,e⟩ := aligned g b
  have w : max (budget g (faults b)+1) (fenceSize g b) ≤ AnchorSize.w1 g b :=
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have h : sectorThreshold g b (2*a) (AnchorSize.w1 g b) ≤ AnchorSize.Q g b := by
    rw [e];exact le_rfl
  obtain ⟨φ,F,pos,B,p,_,k,nail,sep,u⟩ :=
    sector f γ Ω b a (AnchorSize.w1 g b) (AnchorSize.Q g b) hg e.ge w h
      (restrict fam ((Nat.sub_le _ _).trans hs)) N W sheet root
  exact ⟨_,_,_,_,_,_,F,pos,B,p,le_rfl,k,nail,sep,fun i ↦ (u i).2⟩

theorem number (g b : ℕ) : boxCount g b + AnchorSize.n0 g b ≤ AnchorSize.n3 g b :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _

theorem padding (g b : ℕ) : marginSize g b ≤ AnchorSize.pad g b :=
  le_trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 3))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

end Anchor

open Anchor

theorem anchoredFence : AnchoredFence := by
  intro V I G _ _ _ _ f γ Ω b g L P hg fam D N Y pos h
  have enough := exact_sizes g b
  exact (initial N Y pos fam h (r := AnchorSize.r3 g b) (w := AnchorSize.w3 g b)
    le_rfl le_rfl (number g b) le_rfl (le_max_right ..) (Nat.lt_of_succ_le (le_max_left ..))
    (order_hg g b) (padding g b) enough).elim id (viaWall b hg fam
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans enough.budget))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns