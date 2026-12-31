import GeneralDeltaIP.FactorTable.Residues
import GroupOptimization.Graphic.GridProgram

/-! # Products of numbered groups

Use the rectangular numbering of the two factors. Each sum requires
two table lookups. The same numbering combines the old label with the
index obtained by evaluating the second labelling on a column.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.FactorTable

open Matrix GroupSFM GroupSFM.Machine

section

variable {n r : ℕ} (L : Labelling.{0} n) (H : Labelling.{0} r)

def numbering : Fin (L.m * H.m) ≃ L.G × H.G :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr L.e H.e)

def adjoin (W : Matrix (Fin r) (Fin n) ℤ) (t : Fin r → ℤ) : Labelling.{0} n where
  m := L.m * H.m
  G := L.G × H.G
  add := inferInstance
  e := numbering L H
  γ j := (L.γ j,IP.evaluate H.γ (W.col j))
  r := (L.r,IP.evaluate H.γ t)

end

variable {Ω : Type*} {E : Env Ω} {n r : Ω → ℕ}
    {L : ∀ i, Labelling.{0} (n i)} {H : ∀ i, Labelling.{0} (r i)}

theorem table (left : SP E (fun i ↦ .fixedTable (L i).e))
    (right : SP E (fun i ↦ .fixedTable (H i).e)) :
    SP E (fun i ↦ .fixedTable (numbering (L i) (H i))) := by
  have count := left.len.mul right.len
  refine count.vec fun _ l a ↦ (count.pull l).vec fun _ k b ↦ ?_
  have g := left.pull (k.trans l)
  have h := right.pull (k.trans l)
  have row := g.get (g.len.gridRow h.len (a.pull k))
  have col := h.get (h.len.unpackVertex g.len (a.pull k))
  exact h.len.packIndex (row.get (g.len.gridRow h.len b))
    (col.get (h.len.unpackVertex g.len b))

theorem combine {v : ∀ i, Fin (r i) → ℤ} {x : ∀ i, (L i).G}
    (hs : ∀ i, E.oracle i = silent)
    (right : SP E (fun i ↦ (H i).input))
    (idx : SP E (fun i ↦ .groupIndex (L i).e (x i)))
    (word : SP E (fun i ↦ .integerVector (v i))) :
    ISP E (fun i ↦ .groupIndex (numbering (L i) (H i)) (x i,IP.evaluate (H i).γ (v i))) := by
  refine (right.evaluateZ word hs).share hs fun _ l val ↦ ?_
  exact ((right.fst.len.pull l).packIndex (idx.pull l) val).integer (l.silent hs)

theorem adjoinCode {W : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {t : ∀ i, Fin (r i) → ℤ}
    (hs : ∀ i, E.oracle i = silent)
    (left : SP E (fun i ↦ (L i).input)) (right : SP E (fun i ↦ (H i).input))
    (mat : SP E (fun i ↦ .integerMatrix (W i))) (target : SP E (fun i ↦ .integerVector (t i))) :
    ISP E (fun i ↦ (adjoin (L i) (H i) (W i) (t i)).input) := by
  have labels : ISP E (fun i ↦ .labels (numbering (L i) (H i))
      (adjoin (L i) (H i) (W i) (t i)).γ) := by
    refine (left.snd.fst.len.integer hs).vec fun D l j ↦ ?_
    have col : SP D (fun i ↦ .integerVector ((W i.1).col i.2)) := by
      refine (mat.len.pull l).vector fun _ k d ↦ ?_
      exact ((mat.pull (k.trans l)).get (i := fun i ↦ i.2) d).entry (j.pull k)
    exact combine (l.silent hs) (right.pull l) ((left.snd.fst.pull l).get (i := fun i ↦ i.2) j) col
  exact ((table left.fst right.fst).integer hs).pair
    (labels.pair (combine hs right left.snd.snd target))

end GroupOptimization.GeneralDeltaIP.Gain.FactorTable
