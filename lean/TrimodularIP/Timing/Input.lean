import TrimodularIP.Timing.CostCode
import TrimodularIP.Timing.Trial

/-!
Construct cyclic labels, fixed rows and the Paper II trial from the original arrays.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

section
variable {m n : ℕ} (P : Label (Fin m) n)

/-- Positions forced to zero, one bit per row. -/
def mask : Value := .vec m fun i ↦ .bit (decide (i ∈ P.fixed))

/-- Input without precomputing group entries, clearing prices or doubling rows. -/
def input (c : Fractions m) (K : ℕ) : Value :=
  .pair (.idx K) (.pair (.integerMatrix P.D) (.pair P.mask (.pair (.integerVector P.H)
    (.pair (.rat P.target) (.fractions c)))))

end

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {P : ∀ u, Label (Fin (m u)) (n u)} {c : ∀ u, Fractions (m u)}

theorem bottomCode (hm : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ .ends (bottom (m u))) :=
  hm.vec fun D _ _ ↦ ((Run.yes D).both (.zeroQ D)).congr fun _ ↦
    by simp [bottom,Value.endpoint]

theorem topCode (hv : SP E (fun u ↦ (P u).mask)) :
    SP E (fun u ↦ .ends (P u).topRow) := by
  refine hv.len.vec fun D l hi ↦ ?_
  have h := ((hv.pull l).get (i := fun j ↦ j.2) hi).holds
  refine ((Run.yes D).both (h.ite (.zeroQ D) (.oneQ D))).congr fun i ↦ ?_
  simp [topRow,Value.endpoint,apply_ite Value.rat]

variable {K : Ω → ℕ} [∀ u, NeZero (K u)]
open EquationProgram.labels

theorem tagsCode (hs : ∀ u, E.oracle u = silent)
    (hk : SP E (fun u ↦ .idx (K u))) (hh : SP E (fun u ↦ .integerVector (P u).H))
    (ht : SP E (fun u ↦ .rat (P u).target)) :
    ISP E (fun u ↦ ((P u).tags (K u)).input) := by
  refine ((cyclicGroup hk).snd.integer hs).pair
    ((ISP.vec (hh.len.integer hs) ?_).pair (residue hs hk ht))
  intro D l hi
  exact residue (l.silent hs) (hk.pull l) ((hh.pull l).entry hi)

theorem trialCode (hs : ∀ u, E.oracle u = silent)
    (hin : SP E (fun u ↦ (P u).input (c u) (K u))) :
    ISP E (fun u ↦ ((P u).trial (c u) (K u)).input) := by
  have hm := hin.snd.fst.len
  have hn := hin.snd.snd.snd.fst.len
  have lo := bottomCode hm
  have hi := topCode (P := P) hin.snd.snd.fst
  have ht := tagsCode (P := P) hs hin.fst hin.snd.snd.snd.fst hin.snd.snd.snd.snd.fst
  have ha := SignedRows.signedMat lo hi hin.snd.fst hn
  have hb := SignedRows.rhsProgram lo hi
  have hc := objectiveCode (P := P) (c := c) hin.snd.fst hn hin.snd.snd.snd.snd.snd
  have hnone : SP E (fun u ↦ .ends (fun _ : Fin (n u) ↦ none)) :=
    hn.vec fun D _ _ ↦ SignedRows.none D
  have heq : SP E (fun u ↦ .vec (m u + m u) fun _ ↦ .bit false) :=
    (hm.add hm).vec fun D _ _ ↦ .no D
  exact (ht.pair ((ha.both (hb.both (hnone.both (hnone.both hc)))).integer hs)).pair
    (heq.integer hs)

end GroupOptimization.TrimodularIP.Label
