import GroupOptimization.RAM.Registers

/-!
# Charged RAM bank operations

The code computes all literal constants from 0 and 1. A read has
a proof of an in-range address. A write tabulates a fresh array
and changes just the indicated slot.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open RAMSim OAI.Optimization.LinearProgramming.RAM

variable {Ω : Type*} {E : Env Ω} {U j a : Ω → ℕ} {s : Ω → Registers}

/-- Literal integers may be negative. -/
theorem literalInt (E : Env Ω) (z : ℤ) : SP E (fun _ ↦ .rat z) := by
  cases z with
  | ofNat n => exact ((const E n).castQ).congr fun _ ↦ by simp
  | negSucc n => exact (const E (n+1)).castQ.negQ.congr fun _ ↦ by simp

theorem literal (E : Env Ω) (q : ℚ) : SP E (fun _ ↦ .rat q) := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  exact ((literalInt E q.num).divQ (const E q.den).castQ (fun _ ↦ hd)).congr
    fun _ ↦ by rw [Rat.num_div_den]

theorem readData (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hj' : ∀ u, j u < U u) :
    SP E (fun u ↦ .rat ((s u).data (j u))) :=
  hs.snd.fst.get (i := fun u ↦ ⟨j u, hj' u⟩) hj

theorem readAddress (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hj' : ∀ u, j u < U u) :
    SP E (fun u ↦ .idx ((s u).index (j u))) :=
  hs.snd.snd.get (i := fun u ↦ ⟨j u, hj' u⟩) hj

private theorem replaceRegister {α : Type} {e : α → Value} {v : Ω → ℕ → α} {x : Ω → α}
    (hv : SP E (fun u ↦ .vec (U u) fun i ↦ e (v u i)))
    (hj : SP E (fun u ↦ .idx (j u))) (hx : SP E (fun u ↦ e (x u))) :
    SP E (fun u ↦ .vec (U u) fun i ↦ e (Function.update (v u) (j u) (x u) i)) := by
  refine hv.len.vec fun D l hi ↦ ?_
  have he := hi.eq (hj.pull l)
  refine (he.ite (hx.pull l) ((hv.pull l).get (i := fun i ↦ i.2) hi)).congr fun i ↦ ?_
  split
  · rename_i h
    rw [h, Function.update_self]
  · rename_i h
    rw [Function.update_of_ne h]

theorem writeData {x : Ω → ℚ} (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .registers (U u) ((s u).putData (j u) (x u))) := by
  have h := replaceRegister (v := fun u ↦ (s u).data) (e := .rat) hs.snd.fst hj hx
  exact ((hs.fst.fst.add (one E)).both hs.fst.snd).both (h.both hs.snd.snd)

theorem writeAddress (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hj : SP E (fun u ↦ .idx (j u))) (hx : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .registers (U u) ((s u).putIndex (j u) (a u))) := by
  have h := replaceRegister (v := fun u ↦ (s u).index) (e := .idx) hs.snd.snd hj hx
  exact ((hs.fst.fst.add (one E)).both hs.fst.snd).both (hs.snd.fst.both h)

theorem setPC (hs : SP E (fun u ↦ .registers (U u) (s u)))
    (hp : SP E (fun u ↦ .idx (a u))) :
    SP E (fun u ↦ .registers (U u) {s u with pc := a u}) :=
  (hp.both hs.fst.snd).both hs.snd

theorem setTag (hs : SP E (fun u ↦ .registers (U u) (s u))) (tag : ℕ) :
    SP E (fun u ↦ .registers (U u) {s u with output := some tag}) :=
  (hs.fst.fst.both ((yes E).both (const E tag))).both hs.snd

end GroupOptimization.GroupSFM.Machine.Run
