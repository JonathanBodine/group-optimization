import GeneralDeltaChallenges.BlockSupply
import GeneralDeltaIP.DifferenceBlocks.Results
import GeneralDeltaIP.ScaleHit.Results

/-! # Restricting to a minimum scale and fixing the bits of its anchor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}
variable {d e m C : ℕ} {a : K} {Z P : Finset V} {b : ℚ}
  {T : Fin m → Tile V (Fin d)}

omit [AddCommGroup G] in
theorem Stock.lower {z z' : ℚ} (h : Stock L F f g B T z) (hz : z' ≤ z) :
    Stock L F f g B T z' :=
  ⟨h.mem,h.primary,h.second,hz.trans h.value,h.split,h.good,
    fun i A => ⟨(h.offers i A).1, hz.trans (h.offers i A).2⟩⟩

theorem charge_le (h : Reward L F) (hb : 0 ≤ b) (X : Finset V) : charge F b X ≤ F X := by
  unfold charge
  split
  next he => rw [he, h.zero]
  exact sub_le_self _ hb

theorem charge_above {X : Finset V} (h : 0 < charge F b X) : b < F X := by
  unfold charge at h
  split at h
  · exact (lt_irrefl _ h).elim
  exact sub_pos.mp h

theorem Degree.fixed [Fintype V] (hf : Degree d f) (B : Finset V) :
    Degree d (fun X => f (B ∪ X)) := by
  apply substitution hf
  intro v
  exact ⟨{v}, by simp, fun X Y h => by simp [h v (mem_singleton_self _)]⟩

theorem inside_delete (h : Reward L F) (hb : B ∈ delete L Z) (hs : S ∈ L) :
    B ∩ S ∈ delete L Z := mem_delete.mpr
  ⟨h.inter (mem_delete.mp hb).1 hs, (mem_delete.mp hb).2.mono_left inter_subset_left⟩

omit [AddCommGroup G] in
theorem Stock.shift (h : Stock (delete L Z) F f g B T (M-b))
    (hr : Reward L F) (hM : ∀ S ∈ delete L Z, F S ≤ M)
    (ha : FixedOn L F f g a) (P : Finset V) :
    FixedOn (delete L P) (charge F b) (fun X => f (B ∪ X)) (fun X => g (B ∪ X)) a := by
  constructor
  · simpa [h.primary] using ha.diff
  intro X hx hpos hg
  have hm := (mem_delete.mp hx).1
  apply ha.rule _ (hr.union (mem_delete.mp h.mem).1 hm)
  · have hu := hr.sup (mem_delete.mp h.mem).1 hm
    have hi := hM _ (inside_delete hr h.mem hm)
    linarith [charge_above hpos, h.value]
  simpa [h.second] using hg

omit [AddCommGroup K] [AddCommGroup G] in
theorem FixedOn.restrict (h : FixedOn L F f g a) (P : Finset V) :
    FixedOn (delete L P) F f g a :=
  ⟨h.diff, fun X hx => h.rule X (mem_delete.mp hx).1⟩

end GroupOptimization.GeneralDeltaIP.PolyHit
