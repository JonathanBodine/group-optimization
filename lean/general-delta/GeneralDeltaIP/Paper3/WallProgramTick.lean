import GeneralDeltaIP.Paper3.WallProgramArcs

/-! # Simultaneous horizontal and vertical packing by cut flips -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


def repair (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  Diamond.flip u (patch M w u m \ back n)

def tick (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  if ready M w u m then
    if ready M (rotate w) (rotate u) m then u
    else rotate (repair M (rotate w) (rotate u) m)
  else repair M w u m

def iterate (M : Menger.Routine) (w : Bits (Tile n)) (m : ℕ) : ℕ → Bits (Place n)
  | 0 => 0
  | j+1 => tick M w (iterate M w m j) m

def complete (M : Menger.Routine) (w : Bits (Tile n)) (u : Bits (Place n)) (m : ℕ) :=
  ready M w u m ∧ ready M (rotate w) (rotate u) m

theorem success (M : Menger.Routine) (w : Bits (Tile n)) (wide : 8*m < n) :
    complete M w (iterate M w m (4*n^2+1)) m := by
  have inv (j) : complete M w (iterate M w m j) m ∨
      (j : ℤ) ≤ score w (iterate M w m j) := by
    induction j with
    | zero => exact .inr (score_bounds w 0).1
    | succ j ih =>
      let u := iterate M w m j
      by_cases good : complete M w u m
      · rw [iterate,tick,ite_eq_left good.1,ite_eq_left good.2]
        exact .inl good
      have pay := ih.resolve_left good
      have step : Update w m u (tick M w u m) := by
        unfold tick
        split
        · rename_i ok
          have no : ¬ ready M (rotate w) (rotate u) m := fun yes ↦ good ⟨ok,yes⟩
          rw [ite_eq_right no]
          obtain ⟨B,h⟩ := separated M no
          exact .along h
        rename_i no
        obtain ⟨B,h⟩ := separated M no
        exact .across h
      have gain : score w (iterate M w m j) < score w (iterate M w m (j+1)) :=
        improve wide step
      right
      omega
  refine (inv _).resolve_right ?_
  have := (score_bounds w (iterate M w m (4*n^2+1))).2
  push_cast
  omega

section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

theorem turnPlane (a : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ plane (rotate (u i)) := by
  refine a.len.vec fun _ l x ↦ (a.len.pull l).vec fun _ t y ↦ ?_
  exact (((a.pull (t.trans l)).get (i := fun i ↦ i.2) y).get
    (i := fun i ↦ i.1.2) (x.pull t))

theorem turnTile (W : ∀ b c, SP E fun i ↦ tiles (w i) b c) (b c : Bool) :
    SP E fun i ↦ tiles (rotate (w i)) b c := by
  have a := W c b
  refine a.len.vec fun _ l x ↦ (a.len.pull l).vec fun _ t y ↦ ?_
  exact (((a.pull (t.trans l)).get (i := fun i ↦ i.2) y).get
    (i := fun i ↦ i.1.2) (x.pull t))

theorem repairCode (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i)) (k : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ plane (repair M (w i) (u i) (m i)) := by
  have d := (W false false).len
  have s := (scanCode M W a k).2.1
  refine a.len.vec fun _ l x ↦ (a.len.pull l).vec fun F t y ↦ ?_
  have bit := (((a.pull l).get (i := fun i ↦ i.2) x).pull t).get (i := fun i ↦ i.2) y
  have pos := numbers (p := fun i ↦ (i.1.2,i.2)) (d.pull (t.trans l)) (x.pull t) y
  have inside := ((s.pull (t.trans l)).mem pos).conj
    ((x.pull t).eq ((Run.const F 2).mul (d.pull (t.trans l)))).neg
  refine (((inside.conj bit.neg).disj (inside.neg.conj bit))).iff fun i ↦ ?_
  simp only [repair,Diamond.flip,patch,Set.mem_sdiff,Set.mem_preimage,back,Set.mem_ofPred,
    Set.mem_toFinset]
  split
  · rename_i good
    rw [show ∀ z : ZMod 2, z + 1 ≠ 0 ↔ ¬z ≠ 0 from by decide]
    simp [good]
  rename_i bad
  simp [bad]

theorem tickCode (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i)) (k : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ plane (tick M (w i) (u i) (m i)) := by
  have first := (scanCode M W a k).1
  have second := (scanCode M (turnTile W) (turnPlane a) k).1
  have h := repairCode M W a k
  have v := turnPlane (repairCode M (turnTile W) (turnPlane a) k)
  exact (first.ite (second.ite a v) h).congr fun i ↦ by unfold tick; split_ifs <;> rfl

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
