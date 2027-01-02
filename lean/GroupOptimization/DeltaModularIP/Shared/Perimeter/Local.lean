import GroupOptimization.DeltaModularIP.Shared.Perimeter.Place
import GroupOptimization.DeltaModularIP.Shared.Switch.Ready

/-! # First locality conclusion, uniformly in the wall and its subdivisions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open Replication PotentialTable TableRegion

variable {F H : Type} {T : Relations.Rel F (Mark D)} {q : F → H} {B' : Set (Site r)}

theorem firstLocal :
    ∀ m, ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 4 ≤ r₀ ∧
      ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F] (U : Relations.Rel F (Steps D)),
        U.map (marks F (Steps D)) = paths (ZMod 2) (lo r) (hi r) D →
        ¬ HasMinor U (Clique.gradient m) → Near D U k b := by
  intro m
  obtain ⟨h,n,s,split⟩ := Switch.localize m
  let a := Fintype.card (Shade (spacing h) × Shade (spacing h))
  let k := a * (4 * ratio n s) + Fintype.card (CornerCode h) + 2 * spacing h + 1
  refine ⟨k,localCost (ratio n s) a + 1,10*(spacing h+1),Nat.succ_pos _,Nat.succ_pos _,
    by omega,?_⟩
  intro r tall D F _ U proj ban
  have room : 2 * spacing h ≤ r := by omega
  obtain ⟨⟨P,hP⟩,corners⟩ := fewCorners r h room
  obtain ⟨H,inst,T,q,B,faith,ev,few,cost,locality⟩ :=
    split U (source (lo r) D) (target (hi r) D) (owner D) (usable r h) (deep r h)
      (far (spacing h)) (shade (spacing h)) (ratio n s) (.inl P)
      proj ban (colors r _) hP (wallReady r h n s D room)
  have parts := trimCorners r h D T q B tall locality
  refine ⟨H,inst,T,q,B ∪ (usable r h)ᶜ,faith,ev,?_,cost.trans (Nat.le_succ _),parts.1,?_⟩
  · refine (Set.ncard_union_le B (usable r h)ᶜ).trans ?_
    change B.ncard ≤ a * (4 * ratio n s) at few
    unfold k
    omega
  intro j hit P Q hp hq meetP meetQ
  have pair := parts.2 j hit P Q hp hq meetP meetQ
  unfold far within close at pair ⊢
  unfold k
  omega

end GroupOptimization.DeltaModularIP.Shared.Perimeter

end
