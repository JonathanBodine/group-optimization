import TrimodularIP.SearchCode.Chart

/-! # Executing the tight chart calculation in rational registers -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

def slacks {m n : ℕ} (X : UnitBox (Fin m) n) (x : Query n) :=
  intVec ℚ X.a + overQ X.Q *ᵥ x

theorem slacks_eq {m n : ℕ} (X : UnitBox (Fin m) n) (x : Query n) (j : Fin m) :
    (slacks X x j : ℝ) = X.slack (liftQ x) j := by
  unfold slack
  change _ = _ + (realMat _ *ᵥ LP.toReal _) _
  rw [LP.cast_mul, slacks, Pi.add_apply, Rat.cast_add]
  simp only [intVec, Rat.cast_intCast]
  rfl

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {x : ∀ i, Query (n i)} {j : ∀ i, Fin (m i)}
    {B : ∀ i, Mat ℤ (n i) (n i)}
    {D : ∀ i, Matrix ((X i).Tight (liftQ (x i))) (Fin (n i)) ℤ}
    {u : ∀ i, Vec ℤ (n i)} {p : Ω → ℤ}

theorem slackCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .rats (slacks (X i) (x i))) := by
  exact h.fst.len.vector fun _ l hj ↦
    ((h.snd.fst.pull l).entry hj).addQ (((h.fst.mulVec hx).pull l).entry hj)

theorem slackOne (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((X i).slack (liftQ (x i)) (j i) = 1))) := by
  refine (((slackCode h hx).entry hj).eqQ (Run.oneQ E)).iff fun i ↦ ?_
  rw [← slacks_eq]; norm_cast

theorem activeCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .mat (overQ (active (X i) (x i)))) := by
  refine h.fst.len.vec fun _ l hj ↦ ?_
  have a := FaceLP.slackZero (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
  have b := slackOne (j := fun i ↦ i.2) (h.pull l) (hx.pull l) hj
  refine (hx.len.pull l).vector fun G t hk ↦ ?_
  have q := (((h.fst.pull l).line hj).pull t).entry hk
  exact ((a.pull t).iteQ q ((b.pull t).iteQ q.negQ (Run.zeroQ G))).congr
    fun i ↦ by simp [overQ, active_apply, apply_ite Int.cast]

theorem orderCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hv : ∀ i, (X i).Vertex (liftQ (x i))) :
    SP E (fun i ↦ .indices fun j ↦ (order (hv i) j).val) := by
  have a := activeCode h hx
  exact a.greedyOrder a.len.empty (fun i ↦ rank (hv i))

theorem basisCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hv : ∀ i, (X i).Vertex (liftQ (x i))) :
    SP E (fun i ↦ .mat (overQ (basis (hv i)))) :=
  (activeCode h hx).pickRows (orderCode h hx hv)

theorem originCode (hb : SP E (fun i ↦ .mat (overQ (B i)))) (hx : SP E (fun i ↦ .rats (x i)))
    (hf : ∀ i, (X i).Frame (liftQ (x i)) (B i) (D i) (u i) (p i)) :
    SP E (fun i ↦ .integerVector (u i)) :=
  (hb.mulVec hx).congr fun i ↦ congrArg Value.rats (origin (hf i))

theorem primeCode (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hf : ∀ i, (X i).Frame (liftQ (x i)) (B i) (D i) (u i) (p i)) :
    SP E (fun i ↦ .rat (p i)) :=
  hb.determinant.absQ.congr fun i ↦ congrArg Value.rat
    (by rw [← (hf i).det, Int.cast_abs, Lattice.Inverse.detCast])

theorem indexCode (hp : SP E (fun i ↦ .rat (p i))) (h : ∀ i, p i = 2 ∨ p i = 3) :
    SP E (fun i ↦ .idx (p i).natAbs) :=
  ((hp.eqZ (Run.literalInt E 2)).iteIdx (.const E 2) (.const E 3)).congr
    fun i ↦ by rcases h i with e|e <;> norm_num [e]

theorem inverseCode (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hd : ∀ i, (B i).det ≠ 0) : SP E (fun i ↦ .mat (overQ (B i))⁻¹) := by
  exact hb.invertQ fun i ↦ by rw [← Lattice.Inverse.detCast]; exact_mod_cast hd i

theorem positionsCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hf : ∀ i, (X i).Frame (liftQ (x i)) (B i) (D i) (u i) (p i)) :
    SP E (fun i ↦ .integerMatrix (Pad.matrix (D i))) := by
  have a := activeCode h hx
  have b := inverseCode hb fun i ↦ (hf i).nonsing
  have r : SP E (fun i ↦ .mat (overQ (active (X i) (x i)) * (overQ (B i))⁻¹)) :=
    a.len.vec fun _ l hj ↦ (b.len.pull l).vector fun _ t hk ↦
      (((a.pull l).line hj).pull t).dot ((b.pull (t.trans l)).matrixColumn hk)
  exact r.congr fun i ↦ congrArg Value.mat (positions (hf i)).symm

end GroupOptimization.TrimodularIP.UnitBox.Chart
