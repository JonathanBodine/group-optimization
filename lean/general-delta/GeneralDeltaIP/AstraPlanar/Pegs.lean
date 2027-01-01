import GeneralDeltaIP.AstraPlanar.Window
import GeneralDeltaIP.AstraPlanar.Fans

/-! # Attaching the split grid to its ordered runs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
namespace GridFlow
variable {p m : ℕ} {e f : Arc p m} {u v : Node} {L : Layout}

def bound (L : Layout) := limit L.p L.m
theorem bound_pos (L : Layout) : 0 < bound L := zero_lt_one.trans (pos _ _)

def plug (L : Layout) (i : Fin 3) : Point := (stair (bound L) i,0)

def place (L : Layout) (v : Fin (3+L.n)) : Point :=
  Fin.addCases (plug L) (fun j ↦
    let c := (cellId L.p L.m).symm j
    loc L.p (.inr (c.2.2,c.1,c.2.1))) v

@[simp] theorem place_port (L : Layout) (i : Fin 3) :
    place L (i.castAdd L.n) = plug L i := by simp [place]

@[simp] theorem place_internal (L : Layout) (j : Fin L.n) :
    place L (j.natAdd 3) = loc L.p (.inr (((cellId L.p L.m).symm j).2.2,
      ((cellId L.p L.m).symm j).1,((cellId L.p L.m).symm j).2.1)) := by simp [place]

theorem place_inj (L : Layout) : Function.Injective (place L) := by
  intro v w h
  induction v using Fin.addCases <;> induction w using Fin.addCases <;> simp only [place_port,place_internal] at h
  · exact congrArg (Fin.castAdd L.n) ((stair_mono (bound_pos L)).injective (congrArg Prod.fst h))
  · have := congrArg Prod.snd h
    simp only [plug] at this
    exact (not_lt.mpr (le_of_eq this.symm) (zero_lt_one.trans (loc_y _ _ _))).elim
  · have := congrArg Prod.snd h
    simp only [plug] at this
    exact (not_lt.mpr this.le (zero_lt_one.trans (loc_y _ _ _))).elim
  · replace h := Sum.inr.inj (loc_inj L.p h)
    simp only [Prod.mk.injEq] at h
    exact congrArg (Fin.natAdd 3) ((cellId L.p L.m).symm.injective
      (Prod.ext (Fin.ext h.2.1) (Prod.ext (Fin.ext h.2.2) h.1)))

theorem cell_place {r a b} (h : Visible L.p L.m (.inr (b,r,a))) :
    place L (L.addr (.inr (b,r,a))) = loc L.p (.inr (b,r,a)) := by
  rw [L.addr_at b ⟨r,h.1⟩ ⟨a,h.2⟩,place_internal]
  simp

theorem marker (L : Layout) (k) : place L (L.addr (.inl k)) = plug L (L.block k) :=
  place_port L _

def spoke (L : Layout) (k : ℕ) := fan (stair (bound L) (L.block k)) (loc L.p (.inl k)).1

def extra (L : Layout) : Node → Set Point
  | .inl k => spoke L k ∪ {loc L.p (.inl k)}
  | .inr _ => ∅

theorem spoke_track (L : Layout) (k) : Track (place L (L.addr (.inl k))) (loc L.p (.inl k)) (spoke L k) := by
  have eq : loc L.p (.inl k) = ((loc L.p (.inl k)).1,1) := Prod.ext rfl (peg _)
  rw [marker,eq]
  exact fan_track _ _

theorem extra_unique (a : z ∈ extra L u) (b : z ∈ extra L v) :
    ∃ k, u = .inl k ∧ v = .inl k := by
  rcases u with i|i <;> rcases v with j|j <;> simp only [extra,mem_union,mem_singleton_iff,notMem_empty] at a b
  have eq : i = j := by
    rcases a with a|rfl <;> rcases b with b|b
    · exact fan_unique ((stair_mono (bound_pos L)).monotone.comp L.block_mono)
        peg_mono.monotone (fun _ _ _ e ↦ peg_mono.injective e) a b
    · rw [b] at a
      exact ((fan_iff.mp a).2.1.ne (peg j)).elim
    · exact ((fan_iff.mp b).2.1.ne (peg i)).elim
    · exact Sum.inl.inj (loc_inj L.p b)
  exact ⟨j,by rw [eq],rfl⟩

theorem extra_off {e : Arc L.p L.m} (h : z ∈ extra L u) (g : z ∈ segment e) : False := by
  cases u with
  | inr => exact h
  | inl k =>
    rcases h with h|h
    · exact not_lt.mpr (segment_ge g) (fan_iff.mp h).2.1
    · rw [mem_singleton_iff] at h
      exact avoids e _ (h ▸ g)

theorem extra_window (vis : Visible L.p L.m u) (h : z ∈ extra L u) : window L.p L.m z := by
  rcases u with i|i
  · rcases h with h|h
    · exact ⟨fan_between h (stair_between (bound_pos L) _) (loc_window vis).1,
        (fan_iff.mp h).1,(fan_iff.mp h).2.1.trans (pos _ _)⟩
    · rw [mem_singleton_iff] at h
      exact h.symm ▸ loc_window vis
  · exact False.elim h

end GridFlow
end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
