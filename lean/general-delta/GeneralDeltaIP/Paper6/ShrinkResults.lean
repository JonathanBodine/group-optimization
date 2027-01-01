import GeneralDeltaIP.Paper6.ShrinkPad

/-! # Removing one unused terminal in the encoded output -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h m n v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

namespace Network.Valid

variable {R : ∀ i, Network (m i+1) (n i) (v i+1)}

theorem shrinkCode (ok : ∀ i, (R i).Valid (B i).pad)
    (data : SP E (fun i ↦ (R i).data)) :
    SP E (fun i ↦ (ok i).shrink.data) := by
  have size : SP E (fun i ↦ .idx (v i+1)) :=
    (data.fst.sub (Run.const E 1)).congr fun _ ↦ by simp
  have orig : SP E (fun i ↦ points (R i).original) := data.snd.fst
  have a := orig.get (i := fun _ ↦ 0) (Run.const E 0)
  have b := orig.get (i := fun _ ↦ Fin.succ 0) (Run.const E 1)
  have len : SP E (fun i ↦ .idx (m i+1)) :=
    (orig.len.sub (Run.const E 1)).congr fun _ ↦ by simp
  have tail : SP E (fun i ↦ points ((R i).original ∘ Fin.succ)) := by
    refine len.vec fun F l j ↦ ?_
    exact (orig.pull l).get (i := fun i ↦ i.2.succ) (j.add (Run.const F 1))
  have sites := Drop.listCode (f := fun i ↦ (R i).original ∘ Fin.succ)
    (fun i ↦ (ok i).separated 0) a b tail
  refine size.both (sites.both (data.snd.snd.len.vec fun _ l j ↦ ?_))
  have component := (data.snd.snd.pull l).get (i := fun i ↦ i.2) j
  have ports := Drop.listCode (f := fun i : Steps n ↦ ((R i.1).piece i.2).sites)
    (fun i ↦ (ok i.1).separated 0) (a.pull l) (b.pull l) component.snd.snd.snd
  exact component.fst.both (component.snd.fst.both (component.snd.snd.fst.both ports))

end Network.Valid

def built (src : Ω → Value) (B : ∀ i, Input (h i) (m i) (n i)) :=
  ∃ (v : Ω → ℕ) (R : ∀ i, Network (m i) (n i) (v i)),
    BitData src (fun i ↦ (R i).data) ∧ ∀ i, (R i).Valid (B i)

theorem unpadCode {src : Ω → Value}
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (made : built src (fun i ↦ (B i).pad)) : built src B := by
  obtain ⟨w,R,data,ok⟩ := made
  have bigger (i : Ω) : ∃ v, w i = v+1 := by
    have bound := Fintype.card_le_of_injective (R i).original (ok i).injective
    simp only [Site,Fintype.card_fin] at bound
    exact ⟨w i - 1,by omega⟩
  choose v e using bigger
  have he : w = fun i ↦ v i + 1 := funext e
  subst w
  refine ⟨v,fun i ↦ (ok i).shrink,bitData_iff.mpr ?_,fun i ↦ (ok i).shrunk⟩
  exact Binary.map (bitData_iff.mp seed) (bitData_iff.mp data) fun _ a ↦
    Network.Valid.shrinkCode (B := B) (R := R) ok a

theorem networkCodeOf (high : HighCode) : NetworkCode := by
  intro Ω src h m n B data ready
  have seed := bitData_iff.mpr (bitData_iff.mp data).fst.fst
  have x := padInput (B := B) data
  have y := padInput (B := fun i ↦ (B i).pad) x
  have z := padInput (B := fun i ↦ (B i).pad.pad) y
  apply unpadCode (B := B) seed
  apply unpadCode (B := fun i ↦ (B i).pad) seed
  apply unpadCode (B := fun i ↦ (B i).pad.pad) seed
  exact high (B := fun i ↦ (B i).pad.pad.pad) z (fun i ↦ (ready i).pad.pad.pad) (fun _ ↦ by omega)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
