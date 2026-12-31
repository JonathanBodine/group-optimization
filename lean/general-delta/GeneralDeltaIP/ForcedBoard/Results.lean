import GeneralDeltaIP.ForcedBoard.Route
import GeneralDeltaIP.MarkedSegments.Results
import GeneralDeltaIP.PlainReturn.Results
import GeneralDeltaIP.ContactReduction.Results
import GeneralDeltaIP.BothReadings.Results
import GeneralDeltaIP.Simultaneous.Results

/-! # Forcing a square fence using only forward readings of the marks

Each selected home segment uses one reading for all its departures.
A physical return therefore gives a negative walk on its own paired
support. Neither an intermediate block nor a second round is needed.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem forcedBoard : ForcedBoard := by
  intro p b s hs
  obtain ⟨z,K,hz,light⟩ := lightReduction s hs
  let r := p+1
  obtain ⟨k,hk,offers⟩ := simultaneous p (2*z) K r
  let n := k + r*(2*z)
  obtain ⟨t,_,select⟩ := independentSet r (K n)
  let d := b+1+t*n
  have small : b < d := by dsimp [d]; omega
  refine ⟨d,small,?_⟩
  intro V I inst f R pack M A trail sub linked robust
  by_contra missing
  have first := bothReadings f R b 3 _ _ (light f R b 6
    (fun h ↦ missing (by
      obtain ⟨D,reg,sh,F,anc⟩ := h
      exact ⟨D,reg,sh,F,fun X sz T C ↦ (anc X sz T C).trans
        (Nat.mul_le_mul_right _ (by decide))⟩)))
  have second := bothReadings f R b 17 _ _ (light f R b 34 missing)
  obtain ⟨L,S,parts⟩ := markedSegments f R A b n d t (by dsimp [n]; omega)
    small (by dsimp [d]; omega) robust M trail sub
  choose P l h cost using Homes.reroute first parts linked
  obtain ⟨e,avoid⟩ := select (fun i ↦ crowded (P i) L (2*z)) cost
  choose T inHome entry req using fun i ↦ Homes.selected parts robust small e i
    (k := k) (z := 2*z) le_rfl (P (e i)) (l _) (h _) (avoid i)
  have paths : PhysicalPaths (inside f R) (L ∘ e) :=
    ⟨fun i ↦ parts.paths.1 (e i),fun _ _ ne ↦ parts.paths.2 (e.injective.ne ne)⟩
  have sh := parts.sheet.shrink (forward_select L e)
  have samples := offers f R b 8 pack second (exterior (inside f R) (forward (L ∘ e)))
    (fun _ _ a ↦ a.1) (exterior_display (inside_display _ _) _) T
    (fun i ↦ ⟨sh.shrink ((inHome i).trans (on_segment (L ∘ e) i)),entry i,req i⟩)
  exact (Nat.not_succ_le_self p) (plainReturn f R p r _ paths pack T inHome samples)

end GroupOptimization.GeneralDeltaIP.Flow
