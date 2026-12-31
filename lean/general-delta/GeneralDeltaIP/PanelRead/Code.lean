import GeneralDeltaIP.PanelRead.Pivot
import GeneralDeltaIP.NormalizeCode.Basic
import GroupOptimization.Minimization.AppendArrays

/-! # Computing the two panel readings with integer division -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel.PivotRead

open Matrix GroupSFM GroupSFM.Machine
open GroupOptimization.GeneralDeltaIP.Normal (cols block nonsingular rank)

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

private theorem divide {d : Ω → ℕ} {z : ∀ i, Fin (m i) → ℤ}
    (hs : ∀ i, E.oracle i = silent)
    (hd : SP E (fun i ↦ .rat (d i))) (pos : ∀ i, 0 < d i)
    (hz : SP E (fun i ↦ .integerVector (z i))) :
    ISP E (fun i ↦ .integerVector (fun a ↦ z i a / (d i : ℤ))) := by
  have den : SP E (fun i ↦ .heights fun _ : Fin (m i) ↦ (d i : ℤ)) := by
    refine hz.len.vector fun _ l _ ↦ ?_
    exact (hd.pull l).congr fun _ ↦ by simp
  have pair := hz.divArrayPass den hs fun i _ ↦ by exact_mod_cast pos i
  exact pair.share hs fun _ l h ↦ h.fst.integer (l.silent hs)

theorem clipCode {t : ∀ i, Fin (m i) → ℤ} (M : ℕ)
    (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .integerVector (t i))) :
    SP E (fun i ↦ .integerVector (clip (n i * M) (t i))) := by
  have cap := (hn.mul (Run.const E M)).castQ
  refine ht.len.vector fun _ l j ↦ ?_
  have b := cap.pull l
  exact (b.negQ.maxQ (b.minQ ((ht.pull l).entry j))).congr fun i ↦ by
    simp [clip]

variable {D : Ω → Gain.Panel} {k L : ℕ} (h : ∀ i, (D i).Valid k L)
  {v : ∀ i, Fin (D i).j → ℤ}

theorem stack (hh : SP E (fun i ↦ .integerMatrix (D i).H))
    (hp : SP E (fun i ↦ .integerMatrix (D i).P)) :
    SP E (fun i ↦ .integerMatrix (D i).A) :=
  Run.concat (U := fun i ↦ Fin (D i).J.n → ℤ)
    (encode := fun _ ↦ Value.integerVector)
    (x := fun i ↦ (D i).H) (y := fun i ↦ (D i).P) hh hp

/-- Use the branch matrix's greedy column order for the sign-corrected
adjugate and for both reading matrices. -/
theorem readCode (hs : ∀ i, E.oracle i = silent)
    (hn : SP E (fun i ↦ .idx (D i).J.n))
    (ha : SP E (fun i ↦ .mat (overQ (D i).A)))
    (hb : SP E (fun i ↦ .integerVector ((D i).rhs (v i))))
    (ht : SP E (fun i ↦ .mat (overQ (D i).J.T)))
    (hw : SP E (fun i ↦ .mat (overQ (D i).J.W))) :
    ISP E (fun i ↦ .pair (.integerVector (recover (h i) (v i) (D i).J.T))
      (.integerVector (recover (h i) (v i) (D i).J.W))) := by
  have tr := ha.transposed hn
  have order := tr.greedyOrder tr.len.empty (fun i ↦ rank (h i).full)
  have pivot : SP E (fun i ↦ .mat (overQ (block (h i).full))) := ha.pickColumns order
  let inverse := fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (h i).full)
  have inv := pivot.integerInverse inverse
  have pos := fun i ↦ (inverse i).pos
  have y := inv.snd.matrixVecZ hb
  have t : SP E (fun i ↦ .integerMatrix ((D i).J.T.submatrix id (cols (h i).full))) :=
    ht.pickColumns order
  have w : SP E (fun i ↦ .integerMatrix ((D i).J.W.submatrix id (cols (h i).full))) :=
    hw.pickColumns order
  exact (divide hs inv.fst pos (t.matrixVecZ y)).pair
    (divide hs inv.fst pos (w.matrixVecZ y))

end GroupOptimization.GeneralDeltaIP.Gain.Panel.PivotRead
