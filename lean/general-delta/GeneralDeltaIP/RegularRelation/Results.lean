import GeneralDeltaIP.RegularRelation.Basic
import GroupOptimization.Minimization.BatchProgram

/-! # Binary programs for identity, composition and inverse image -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix GroupSFM GroupSFM.Machine BinaryCode RelationMatrix
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r s n p : Ω → ℕ}

private theorem stackCode {A : ∀ i, Rect (r i) (n i)} {B : ∀ i, Rect (s i) (n i)}
    (a : SP E (fun i ↦ matrix (A i))) (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (stack (A i) (B i))) :=
  Run.concat (U := fun i ↦ Fin (n i) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
    (x := fun i ↦ (A i).row) (y := fun i ↦ (B i).row) a b

private theorem besideCode {A : ∀ i, Rect (r i) (n i)} {B : ∀ i, Rect (r i) (p i)}
    (a : SP E (fun i ↦ matrix (A i))) (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (beside (A i) (B i))) := by
  refine a.len.vec fun _ l j ↦ ?_
  exact Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := fun i : Steps r ↦ A i.1 i.2) (y := fun i ↦ B i.1 i.2)
    ((a.pull l).get (i := fun i ↦ i.2) j) ((b.pull l).get (i := fun i ↦ i.2) j)

private theorem zeroCode (dr : SP E (fun i ↦ .idx (r i))) (dn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (0 : Rect (r i) (n i))) :=
  dr.vec fun _ l _ ↦ (dn.pull l).vec fun F _ _ ↦ (Run.no F).congr fun _ ↦ by simp

private theorem sidesCode {A : ∀ i, Rect (r i) (n i + p i)}
    (dn : SP E (fun i ↦ .idx (n i))) (dp : SP E (fun i ↦ .idx (p i)))
    (a : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ matrix (left (p i) (A i))) ∧ SP E (fun i ↦ matrix (right (n i) (A i))) := by
  constructor
  · refine a.len.vec fun _ l j ↦ ?_
    have row := (a.pull l).get (i := fun i ↦ i.2) j
    refine (dn.pull l).vec fun _ q k ↦ ?_
    exact (row.pull q).get (i := fun i ↦ i.2.castAdd (p i.1.1)) k
  refine a.len.vec fun _ l j ↦ ?_
  have row := (a.pull l).get (i := fun i ↦ i.2) j
  refine (dp.pull l).vec fun _ q k ↦ ?_
  exact (row.pull q).get (i := fun i ↦ i.2.natAdd (n i.1.1)) ((dn.pull (q.trans l)).add k)

theorem identityLinkCode : IdentityLinkCode := by
  intro Ω E n dn
  have eye := identityCode dn
  exact tableCode (dn.add dn) (besideCode eye eye)

theorem chainCode : ChainCode := by
  intro Ω E n p k M N dn dp dk m a
  obtain ⟨first,mid⟩ := sidesCode dn dp m
  obtain ⟨mid',last⟩ := sidesCode dp dk a
  have test := stackCode mid mid'
  have rows := dualCode test.len (transposeCode test dp)
  have outer := stackCode (besideCode first (zeroCode m.len dk))
    (besideCode (zeroCode a.len dn) last)
  exact tableCode (dn.add dk) (product rows outer (dn.add dk))

theorem backCode : BackCode := by
  intro Ω E n p M B dn dp m b
  exact chainCode (k := fun _ ↦ 0) (M := M) (N := B) dn dp (Run.const E 0) m b

end GroupOptimization.GeneralDeltaIP.RecoverRegular
