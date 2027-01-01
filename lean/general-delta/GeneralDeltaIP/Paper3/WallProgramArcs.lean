import GeneralDeltaIP.Paper3.WallProgramTiles

/-! # The graph input and the two Menger outputs -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


def choice (w : Bits (Tile n)) (u : Bits (Place n)) (p q : Place n) (b c : Bool) :=
  ∃ j k, test w u p q ((j,b),(k,c))

theorem choice_iff (w : Bits (Tile n)) (u : Bits (Place n)) (p q : Place n) :
    (choice w u p q false false ∨ choice w u p q false true) ∨
      (choice w u p q true false ∨ choice w u p q true true) ↔ arrows w u p q := by
  have one {b c} : choice w u p q b c → arrows w u p q := by
    rintro ⟨j,k,eq,rfl,rfl⟩
    exact ⟨((j,b),(k,c)),eq,rfl,rfl⟩
  constructor
  · rintro ((h | h) | (h | h)) <;> exact one h
  rintro ⟨⟨⟨j,b⟩,⟨k,c⟩⟩,eq,rfl,rfl⟩
  cases b <;> cases c
  · exact .inl (.inl ⟨j,k,eq,rfl,rfl⟩)
  · exact .inl (.inr ⟨j,k,eq,rfl,rfl⟩)
  · exact .inr (.inl ⟨j,k,eq,rfl,rfl⟩)
  exact .inr (.inr ⟨j,k,eq,rfl,rfl⟩)

section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

theorem arcCode (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i))
    (s : SP E fun i ↦ .idx (x i).val) (t : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .bit (decide (arcs (w i) (u i) (x i) (y i))) := by
  have d := (W false false).len
  obtain ⟨f,g⟩ := parts (x := x) d s
  obtain ⟨v,h⟩ := parts (x := y) d t
  have test' := fun b c ↦ testCode (p := fun i ↦ (num (n i)).symm (x i))
    (q := fun i ↦ (num (n i)).symm (y i)) b c (W b c) a f g v h
  exact (((test' false false).disj (test' false true)).disj
    ((test' true false).disj (test' true true))).iff fun i ↦ choice_iff _ _ _ _

theorem arcsCode (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ .vec (count (n i)) fun x ↦ .vec (count (n i)) fun y ↦
      .bit (decide (arcs (w i) (u i) x y)) := by
  have d := size (W false false).len
  refine d.vec fun _ l x ↦ (d.pull l).vec fun _ r y ↦ ?_
  exact arcCode (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
    (fun b c ↦ (W b c).pull (r.trans l)) (a.pull (r.trans l)) (x.pull r) y

theorem scanCode (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i)) (k : SP E fun i ↦ .idx (m i)) :
    (SP E fun i ↦ .bit (decide (ready M (w i) (u i) (m i)))) ∧
    (SP E fun i ↦ .mask (M.A (arcs (w i) (u i)) (west (n i)) (east (n i)) (m i)).toFinset) ∧
    (SP E fun i ↦ .vec (m i+1) fun j ↦ .mask (paths M (w i) (u i) (m i) j).toFinset) := by
  have d := (W false false).len
  have graph := arcsCode W a
  exact ⟨M.flagCode (size d) k graph (westCode d) (eastCode d),
    M.aCode (size d) k graph (westCode d) (eastCode d),
    M.dCode (size d) k graph (westCode d) (eastCode d)⟩

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
