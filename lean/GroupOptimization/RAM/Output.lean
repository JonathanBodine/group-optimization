import GroupOptimization.RAM.Simulation

/-!
# Extracting the five payloads from the final scalar bank

All offsets are computed from the supplied dimensions. A single shared
final state suffices even though the payloads may overlap in memory.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RAMSim OAI.Optimization.LinearProgramming

variable {Ω : Type*} {E : Env Ω} {U m d j : Ω → ℕ} {s : Ω → Registers}

theorem readRAMVector (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hd : SP E (fun u ↦ .idx (d u)))
    (h : ∀ u, j u + d u ≤ U u) :
    SP E (fun u ↦ .rats (readVector (s u) (j u) (d u))) := by
  refine hd.vector fun D l hi ↦ ?_
  exact (hs.pull l).readData ((hj.pull l).add hi) fun i ↦
    (Nat.add_lt_add_left i.2.isLt _).trans_le (h i.1)

theorem payloads (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hm : SP E (fun u ↦ .idx (m u))) (hd : SP E (fun u ↦ .idx (d u)))
    (h : ∀ u, 2 * (m u + d u) < U u) :
    SP E (fun u ↦ .lpResult (m u) (d u) (s u)) := by
  refine hs.share fun D l hv _ ↦ ?_
  have hm' := hm.pull l
  have hd' := hd.pull l
  have h' (u : Ω) : 2 * (m (id u) + d (id u)) < U u := h u
  have cert := hv.readRAMVector (zero D) hm' fun u ↦ by specialize h' u; omega
  have point := hv.readRAMVector (zero D) hd' fun u ↦ by specialize h' u; omega
  have dual := hv.readRAMVector hd' hm' fun u ↦ by specialize h' u; omega
  have val := hv.readData (hd'.add hm') fun u ↦ by specialize h' u; omega
  have ray := hv.readRAMVector hd' hd' fun u ↦ by specialize h' u; omega
  exact hv.fst.snd.snd.both (cert.both (point.both (dual.both (val.both ray))))

end GroupOptimization.GroupSFM.Machine.Run
