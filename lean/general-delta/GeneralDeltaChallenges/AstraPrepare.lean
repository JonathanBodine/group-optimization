import GeneralDeltaChallenges.AstraSystems
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GeneralDeltaChallenges.Paper6ArityTheorem

/-! # Theorem 11.3. Input with redundant rows, signed terminal lists and arbitrary block sizes. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

/-- Greedy row selection gives priority to the private matrix. -/
def matrix := ((overQ F.M).fromRows (overQ F.P)).submatrix finSumFinEquiv.symm id

def first := univ.image (fun i : Fin F.f ↦ finSumFinEquiv (n := F.t) (.inl i))

def keep := Greedy.extend (matrix F) (first F)

def verts := univ.filter fun j : Fin F.t ↦ finSumFinEquiv (.inr j) ∈ keep F

def rows (b : Fin n) := univ.filter fun i : Fin F.f ↦
  finSumFinEquiv (.inl i) ∈ keep F ∧ ∃ j ∈ F.S b, F.M i j ≠ 0

abbrev height (b) := (rows F b).card
abbrev width (b) := (F.S b).card
abbrev vr := (verts F).orderEmbOfFin rfl
abbrev pr (b) := (rows F b).orderEmbOfFin rfl
abbrev col (b) := (F.S b).orderEmbOfFin rfl

/-- We can add unused terminals, including zero, before invoking the local
routine since the new link graph, not the old one, controls the formula. -/
def block (b : Fin n) : Dense (height F b) (verts F).card (width F b) where
  M := F.M.submatrix (pr F b) (col F b)
  P := F.P.submatrix (vr F) (col F b)
  positive j := decide (vr F j ∉ F.neg b)

def panel := Dense.panel (block F) (fun i : Empty ↦ i.elim)

def pos : Physical (width F) Empty → Fin n :=
  Sum.elim (fun j ↦ col F j.1 j.2) Empty.elim

def source := Value.pair (.pair (.idx 1) (.rat 1))
  (.pair (.idx F.t) F.encode)

def dense : Value := .pair (.pair (.idx 1) (.rat 1))
  (.vec n fun j ↦ (block F j).data)

def tags := Value.pair (.mask (verts F))
  (.vec n fun j ↦ .pair (.mask (F.S j)) (.vec (verts F).card fun i ↦ .bit ((block F j).positive i)))

/-- Each input block has a replacement network and local TU bases.
The signs, column numbering and surviving vertex names accompany it. -/
structure Result where
  v : Fin n → ℕ
  net : ∀ i, Network (verts F).card (width F i) (v i)
  archive : ∀ i, Explicit.Archive (net i)

def Result.data (R : Result F) := Value.pair (tags F) (.vec n fun i ↦ (R.archive i).data)

structure LocalData (R : Result F) : Prop where
  exactBlock : ∀ i, (R.net i).Replaces (panel F |>.block i)
  bases : ∀ i, (R.archive i).Valid

end GroupOptimization.GeneralDeltaIP.Astra.Three
