import GeneralDeltaIP.PanelBest.Selection
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowDiv

/-! # A binary-time minimum over the tagged array

The arithmetic program receives the whole array and price vector. It
tests for a present entry before selecting a minimum, so no index is
required when the length is zero. Its register bounds are charged to
the actual inputs, including the widths of the candidate words.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n l : Ω → ℕ}
  {c : ∀ i, Fin (n i) → ℤ}

namespace Selection

private theorem score {x : ∀ i, Entry (n i)}
    (price : SP E (fun i ↦ .integerVector (c i))) (word : SP E (fun i ↦ encode (x i))) :
    SP E (fun i ↦ .rat (c i ⬝ᵥ (x i).x : ℤ)) := by
  refine Run.dotZ (x := c) (y := fun i ↦ (x i).x) price ?_
  refine (word.fst.holds.ite word.snd (zeroProgram price.len)).congr fun i ↦ ?_
  split
  · rfl
  next ht => rw [(x i).empty ht]; rfl

variable {a : ∀ i, Fin (l i) → Entry (n i)}

def array {n l : ℕ} (a : Fin l → Entry n) := Value.vec l fun j ↦ encode (a j)

private theorem test (price : SP E (fun i ↦ .integerVector (c i)))
    (items : SP E (fun i ↦ array (a i))) {k : ∀ i, Fin (l i)}
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide (Wins (c i) (a i) (k i)))) := by
  have x := items.get (i := k) hk
  have hx := score (x := fun i ↦ a i (k i)) price x
  refine (x.fst.holds.conj (items.len.all (R := fun i j ↦ (a i j).tag = true →
    c i ⬝ᵥ (a i (k i)).x ≤ c i ⬝ᵥ (a i j).x) ?_)).iff fun _ ↦ Iff.rfl
  intro D r hj
  have y := (items.pull r).get (i := fun i ↦ i.2) hj
  have hy := score (x := fun i : Steps l ↦ a i.1 i.2) (price.pull r) y
  exact y.fst.holds.imp (((hx.pull r).leQ hy).iff fun _ ↦ Int.cast_le)

private theorem select (price : SP E (fun i ↦ .integerVector (c i)))
    (items : SP E (fun i ↦ array (a i))) (ex : ∀ i, ∃ j, Wins (c i) (a i) j) :
    SP E (fun i ↦ encode (a i (Machine.pick (ex i)))) := by
  have index := items.len.selectIndex (R := fun i ↦ Wins (c i) (a i)) ex
    fun _ r hj ↦ test (k := fun i ↦ i.2) (price.pull r) (items.pull r) hj
  exact items.get (i := fun i ↦ Machine.pick (ex i)) index

theorem run (seed : Binary src (fun _ ↦ Seed.seed true))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (items : Binary src (fun i ↦ array (a i))) :
    Procedure src (fun i ↦ Best (c i) (fun j ↦ encode (a i j))) := by
  let C := fun i ↦ ∃ j, (a i j).tag = true
  have present : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed items fun _ g ↦ g.len.any (R := fun i j ↦ (a i j).tag = true) ?_
    exact fun _ r hj ↦ ((g.pull r).get (i := fun i ↦ i.2) hj).fst.holds
  refine Procedure.branch (C := C) present ?_ ?_
  · let π := Subtype.val (p := C)
    have ex := fun i ↦ exists_winner (c (π i)) (a (π i)) i.property
    have out := Binary.map (seed.pull π) ((price.pair items).pull π)
      fun _ g ↦ select (a := fun i ↦ a (π i)) (c := fun i ↦ c (π i)) g.fst g.snd ex
    exact out.result fun i ↦ best _ _ (Machine.pick_spec (ex i))
  have no : Binary src (fun _ ↦ noResult) :=
    Binary.map seed items fun D _ ↦ (Run.no D).both (.no D)
  exact (no.pull Subtype.val).result fun i ↦ missing _ _ i.property

end Selection

theorem bestCode {v : ∀ i, Fin (l i) → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (items : Binary src (fun i ↦ .vec (l i) (v i)))
    (ok : ∀ i j, Candidate (n := n i) (v i j)) :
    Procedure src (fun i ↦ Best (c i) (v i)) := by
  choose a ha using fun i j ↦ Selection.shape (ok i j)
  have he : v = fun i j ↦ Selection.encode (a i j) := funext fun i ↦ funext (ha i)
  rw [he] at items ⊢
  exact Selection.run (a := a) seed price items

end GroupOptimization.GeneralDeltaIP.Gain.Panel
