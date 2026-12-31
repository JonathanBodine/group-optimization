import GeneralDeltaChallenges.EnvelopeList
import GeneralDeltaIP.SmallSets.Results
import GeneralDeltaIP.BinaryProduct.Results
import GeneralDeltaIP.BinaryAlgebra.Results

/-! # Enumerating majority rows via bounded sets of coefficient indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open GroupSFM GroupSFM.Machine BinaryCode Stable Graphic.Grid
open scoped Classical

theorem majorityCode : MajorityCode := by
  intro Ω E n Y width data
  have trans := transposeCode data width
  refine width.vec fun D l j ↦ ?_
  have col := (trans.pull l).get (i := fun i ↦ i.2) j
  have votes := (supportCode col).card
  refine ((Run.const D 3).le votes).iff fun i ↦ ?_
  change 3 ≤ (nz (fun k ↦ Y i.1 k i.2)).card ↔ majority (Y i.1) i.2 ≠ 0
  simp [nz, majority]

private def slots (b k : ℕ) : Stable.Numbering (Fin b × Fin 5 × Fin k) :=
  (Numbering.fin b).prod ((Numbering.fin 5).prod (Numbering.fin k))

private theorem prod_pack {X Y : Type} (M : Stable.Numbering X) (N : Stable.Numbering Y)
    (i : Fin M.n) (j : Fin N.n) : (M.prod N).e (pack i j) = (M.e i, N.e j) :=
  congrArg (Equiv.prodCongr M.e N.e) (finProdFinEquiv.symm_apply_apply (i,j))

private theorem slot_eq {b k : ℕ} (i : Fin b) (j : Fin 5) (t : Fin k) :
    (slots b k).e (pack i (pack j t)) = (i, j, t) := by
  exact (prod_pack (Numbering.fin b) ((Numbering.fin 5).prod (Numbering.fin k))
    i (pack j t)).trans (congrArg (Prod.mk i)
      (prod_pack (Numbering.fin 5) (Numbering.fin k) j t))

private theorem coefficientCode {Ω : Type} {E : Env Ω} {k : Ω → ℕ} {b : ℕ}
    {L : ∀ i, Slots b (k i)} {u : Ω → Fin b}
    (size : SP E (fun i ↦ .idx (k i))) (bits : SP E (fun i ↦ (slots b (k i)).bits (L i)))
    (row : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ matrix (coefficients (L i) (u i))) := by
  unfold Numbering.bits Numbering.table at bits
  have five := Run.const E 5
  refine five.vec fun _ l j ↦ (size.pull l).vec fun _ t v ↦ ?_
  have pos := (size.pull (t.trans l)).packIndex (j.pull t) v
  have key := ((five.mul size).pull (t.trans l)).packIndex (row.pull (t.trans l)) pos
  have answer := (bits.pull (t.trans l)).get
    (i := fun i ↦ pack (u i.1.1) (pack i.1.2 i.2)) key
  refine answer.congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  simp [slot_eq, coefficients]

private theorem decodeCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {b : ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {L : ∀ i, Slots b (keys (A i)).card}
    (width : SP E (fun i ↦ .idx (n i)))
    (mat : SP E (fun i ↦ matrix (basis (A i))))
    (bits : SP E (fun i ↦ (slots b (keys (A i)).card).bits (L i))) :
    SP E (fun i ↦ matrix (decoded (A i) (L i))) := by
  refine (Run.const E b).vec fun D l u ↦ ?_
  have entries := coefficientCode (Ω := Steps fun _ : Ω ↦ b) (E := D)
    (L := fun i ↦ L i.1) (u := fun i ↦ i.2)
    (mat.len.pull l) (bits.pull l) u
  exact majorityCode (width.pull l) (product entries (mat.pull l) (width.pull l))

theorem enumerate_of (encode : Encodable) : Enumerate := by
  intro b Ω E r n A width data
  let M := fun i ↦ slots b (keys (A i)).card
  let count := fun i ↦ ((M i).n + 1) ^ (10*b)
  let F := fun i (j : Fin (count i)) ↦ decoded (A i) (smallSet (M i) (10*b) j)
  have mat := (basisCode width data).2.2
  have size : SP E (fun i ↦ .idx (M i).n) :=
    (Run.const E b).mul ((Run.const E 5).mul mat.len)
  refine ⟨count, F, ?_, ?_⟩
  · refine (smallCount (10*b) size).vec fun _ l j ↦ ?_
    have bits := smallCode (10*b) (L := fun i : Steps count ↦ M i.1)
      (a := fun i ↦ i.2) (size.pull l) j
    exact decodeCode (Ω := Steps count) (A := fun i ↦ A i.1) (b := b)
      (L := fun i ↦ smallSet (M i.1) (10*b) i.2) (width.pull l) (mat.pull l) bits
  intro i B guesses
  obtain ⟨L, bound, eq⟩ := encode (A i) B guesses
  obtain ⟨j, hj⟩ := smallSet_covers (M i) (10*b) L bound
  exact ⟨j, by unfold F; rw [hj, eq]⟩

end GroupOptimization.GeneralDeltaIP.Envelope
