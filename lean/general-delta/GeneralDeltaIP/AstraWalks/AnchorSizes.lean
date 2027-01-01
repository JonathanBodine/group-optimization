import GeneralDeltaIP.AstraWalks.FromFailure

/-! # Numerical room in the prescribed anchor dimensions -/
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


theorem numeric (s q L m l v N n τ : ℕ)
    (hs : 2 ≤ s) (hq : s < q) (height : s+(s-1)*wallBound q ≤ L)
    (hl : 0 < l) (hv : v = 201*(L+m+s+1)) (hN : N = 12*v+12)
    (hn : N*(v+2*m+2*(3*l)) ≤ n) (hτ : τ = 4*(L+m+l+3)) :
    Enough s q L m l N n τ := by
  have a : 12*(v+2*m+2*(3*l)) ≤ n :=
    (Nat.mul_le_mul_right _ (show 12 ≤ N by omega)).trans hn
  exact ⟨hs,hq,height,by omega,by omega,by omega,by omega,hl⟩

theorem order_min (g b : ℕ) : 2 ≤ orderSize g b := by unfold orderSize;omega

theorem threshold_min (g b r w : ℕ) : orderSize g b < sectorThreshold g b r w :=
  lt_of_lt_of_le (show orderSize g b < 2*orderSize g b+2*marginSize g b+1 by omega)
    (le_max_left ..)

theorem exact_sizes (g b : ℕ) :
    Enough (orderSize g b) (AnchorSize.Q g b) (AnchorSize.L g b) (faults b) (marginSize g b)
      (AnchorSize.n0 g b) (AnchorSize.n g b) (AnchorSize.pad g b) := by
  apply numeric _ _ _ _ _ (AnchorSize.v g b) _ _ _ (order_min g b)
    (threshold_min g b _ _) le_rfl (by unfold marginSize;omega) rfl rfl _ rfl
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem aligned (g b : ℕ) : ∃ a, 2*a = AnchorSize.r1 g b := by
  unfold AnchorSize.r1 fenceSize marginSize
  refine ⟨3*(50*(faults b + demand g + 2))*boxCount g b + 100*(faults b + demand g + 2),?_⟩
  ring

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
