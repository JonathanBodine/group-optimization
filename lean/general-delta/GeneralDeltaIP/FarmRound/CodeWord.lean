import GeneralDeltaIP.FarmRound.CodeHeights

/-! # Reading the selected words and their joint acceptance bit -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Stable
open scoped Classical

variable {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
  {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ}

private theorem replies (sel : SelCode select)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .vec (s i) fun j ↦
      (select ((F i).site j) (place ((F i).path j) (y i))).input) := by
  have count : Binary src (fun i ↦ .idx (s i)) := Binary.map seed data.snd.fst fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start := key.fst.seq (seed.pull Sigma.fst)
  have arg := key.fst.seq (data.pull Sigma.fst)
  obtain ⟨site,path⟩ := fetch (F := fun i : Steps s ↦ F i.1) (j := fun i ↦ i.2) start arg key.snd
  have placed := placeCode (A := fun i : Steps s ↦ (F i.1).path i.2)
    start path (key.fst.seq (v.pull Sigma.fst))
  refine Binary.tab count (bitData_iff.mp ?_)
  exact sel (D := fun i : Steps s ↦ (F i.1).site i.2)
    (h := fun i ↦ place ((F i.1).path i.2) (y i.1))
    (bitData_iff.mpr start) (bitData_iff.mpr site) (bitData_iff.mpr placed) (fun i ↦ ok i.1 i.2)

theorem wordCode (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i)))
    {b : ∀ i, Fin (n i) → Bool}
    (mask : BitData src (fun i ↦ .mask (Clause.Tested.bits (b i)))) :
    BitData src (fun i ↦ (F i).encode (word (F i) select (y i) (b i))) ∧
    BitData src (fun i ↦ .bit (decide (ready (F i) select (y i) (b i)))) := by
  rw [bitData_iff] at seed data v mask
  have r := replies (F := F) sel seed data ok (roundCode (b := b) seed v mask)
  constructor
  · exact bitData_iff.mpr (Binary.map seed r fun _ h ↦
      h.len.vec fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).snd)
  refine bitData_iff.mpr (Binary.map seed r fun _ h ↦ ?_)
  refine (h.len.all (R := fun i j ↦ live (F i) select (y i) j
    (localBits ((F i).path j) (b i))) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  exact ((h.pull l).get (i := fun i ↦ i.2) j).fst.holds.iff fun _ ↦ by
    simp [place_roundAt,live,entry]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
