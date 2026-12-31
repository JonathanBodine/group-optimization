import GeneralDeltaIP.FarmExceptions.Apply

/-! # Exception branches preserving every attainable mark at no loss -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open TrimodularIP.Margin Exc

private theorem tableCode {Ω : Type} {E : Env Ω} {s B p : Ω → ℕ} {g : ℕ}
    {L : ∀ i, Labelling.{0} (p i)} {j : ∀ i, Fin (Exc.count (s i) (B i) (L i).m g)}
    (size : SP E (fun i ↦ .idx (s i))) (R : SP E (fun i ↦ .idx (B i)))
    (lab : SP E (fun i ↦ (L i).input)) (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .vec (s i) (command (L i) (Exc.list (s i) (B i) g (L i) (j i)))) := by
  refine size.vec fun D l site ↦ ?_
  exact commandCode (E := D) (s := fun i ↦ s i.1) (B := fun i ↦ B i.1)
    (p := fun i ↦ p i.1) (g := g) (L := fun i ↦ L i.1) (u := fun i ↦ j i.1)
    (j := fun i ↦ i.2) (size.pull l) (R.pull l) (lab.pull l) (key.pull l) site

theorem farmExceptions : FarmExceptions := by
  intro Ω src g n s p B F L γ seed data bound labels tags hv hl order
  have one : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp seed
  have arg := bitData_iff.mp data
  have lab := bitData_iff.mp labels
  have radius := bitData_iff.mp bound
  let m := fun i ↦ Exc.count (s i) (B i) (L i).m g
  let A := fun i ↦ Exc.list (s i) (B i) g (L i)
  have size : Binary src (fun i ↦ .idx (s i)) :=
    Binary.map one arg.snd.fst fun _ u ↦ u.len
  have count : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map one (size.pair (radius.pair lab)) fun _ u ↦ ?_
    exact Stable.smallCount (g-1) (u.fst.mul (widthCode u.snd.fst (orderCode (L := L) u.snd.snd)))
  let branch := fun i : Steps m ↦ Value.pair (src i.1) (.idx i.2.val)
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start : Binary branch (fun _ ↦ Seed.seed true) := key.fst.seq (one.pull Sigma.fst)
  have large := key.fst.seq ((size.pair (radius.pair lab)).pull Sigma.fst)
  have cmds : Binary branch (fun i ↦ .vec (s i.1) (command (L i.1) (A i.1 i.2))) := by
    refine Binary.map start (large.pair key.snd) fun _ u ↦ ?_
    exact tableCode (Ω := Steps m) (s := fun i ↦ s i.1) (B := fun i ↦ B i.1)
      (p := fun i ↦ p i.1) (g := g) (L := fun i ↦ L i.1) (j := fun i ↦ i.2)
      u.fst.fst u.fst.snd.fst u.fst.snd.snd u.snd
  obtain ⟨r,ok,code⟩ := applyBranch (g := g) (src := branch)
    (F := fun i : Steps m ↦ F i.1) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (G := fun i ↦ A i.1 i.2) start (key.fst.seq (arg.pull Sigma.fst))
    (key.fst.seq (lab.pull Sigma.fst)) (key.fst.seq ((bitData_iff.mp tags).pull Sigma.fst)) cmds
    (fun i ↦ hv i.1) (fun i ↦ order i.1)
  let I := fun i j ↦ boxes (ok ⟨i,j⟩)
  refine ⟨m,I,bitData_iff.mpr count,bitData_iff.mpr (Binary.tab
    (v := fun i j ↦ ((F i).restrict (I i j)).input) count code),?_,?_⟩
  · exact fun i j ↦ narrows (ok ⟨i,j⟩) (Exc.bound (order i) j)
  · intro i
    have card : Fintype.card (L i).G ≤ g := by
      rw [Fintype.card_congr (L i).e.symm,Fintype.card_fin]
      exact order i
    exact covers (γ := γ i) (hv i) (hl i) card (A := A i) complete
      (wins := fun j ↦ r ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
