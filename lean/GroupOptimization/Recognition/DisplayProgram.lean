import GroupOptimization.Recognition.Display
import GroupOptimization.Recognition.TokenProgram

/-!
# Charging local graph and matrix payloads

Graph names are compared and clipped entirely in rational registers.
Both dimensions of any materialized matrix are bounded by charged
indices. Large counts on malformed streams never serve directly as
loop bounds.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Recognition

variable {Ω : Type*} {E : Env Ω} {x : Ω → List ℤ} {e v : Ω → ℕ}

theorem readEndpoints (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) (hv : SP E (fun u ↦ .rat (v u))) :
    SP E (fun u ↦ .slotIDs fun i ↦ (endpoint (v u) (e u) (x u) i).val) := by
  refine he.vector fun _ l hi ↦ ?_
  exact (((hx.pull l).readName hi).minQ (hv.pull l)).congr fun _ ↦ by simp [endpoint]

theorem readGraphData (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) (hv : SP E (fun u ↦ .rat (v u))) :
    SP E (fun u ↦ .signedGraph (readGraph (v u) (e u) (x u))) := by
  have ht := hx.readEndpoints he hv
  have hh := (hx.listDrop he).readEndpoints he hv
  have h : SP E (fun u ↦ .rat ((v u + 1 : ℕ) : ℚ)) :=
    (hv.addQ (oneQ E)).congr fun _ ↦ by simp
  exact h.both (ht.both hh)

theorem readDisplayData (hx : SP E (fun u ↦ .tokens (x u)))
    (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .signedDisplay (readDisplay (e u) (x u))) := by
  have hz := hx.readToken (zero E)
  have hp := hx.listDrop (const E 2)
  have hv : SP E (fun u ↦ .rat ((name (x u) 1 - 1 : ℕ) : ℚ)) := by
    have hn := hx.readName (one E)
    refine (((hn.maxQ (oneQ E)).subQ (oneQ E))).congr fun u ↦ ?_
    have h : name (x u) 1 - 1 = max (name (x u) 1) 1 - 1 := by omega
    rw [h, Nat.cast_sub (le_max_right _ _)]
    simp
  have hg := hp.readGraphData he hv
  have hm := hp.readMatrixZ (hx.readCount (one E)) he
  have h := (hz.eqQ (oneQ E)).ite ((one E).both hg) ((const E 2).both hm)
  refine ((hz.eqQ (zeroQ E)).ite ((zero E).both hg) h).congr fun u ↦ ?_
  simp only [readDisplay, Int.cast_eq_zero, Int.cast_eq_one]
  split_ifs <;> rfl

end GroupOptimization.GroupSFM.Machine.Run
