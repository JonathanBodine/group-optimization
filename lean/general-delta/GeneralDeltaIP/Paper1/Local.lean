import GeneralDeltaIP.Paper1.Input
import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.FiniteRun

/-! # A finite window for a normalized equation space

Adapt the affine and ray arguments of Paper II, OrderedEquations, to an
arbitrary cap on the whole equation space. No minor bound is required
on a distinguished initial subsystem.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open TrimodularIP.Program Circuits FiniteBox

namespace Local

variable {D g : ℕ} {Ω : Type*} {E : Env Ω}

abbrev model (J : Center.Data) : Presentation false :=
  ⟨J.p, J.n, J.L, J.sys.lower, J.sys.upper, J.c, fun i ↦ whole (J.sys.T i), whole J.sys.b⟩

theorem real_whole {n : ℕ} (v : Vec ℤ n) : ratVec ℝ (whole v).val = intVec ℝ v := by
  ext; simp [whole_val, ratVec, intVec]

theorem affine (J : Center.Data) (x : Vec ℝ J.n) :
    (model J).affine x ↔ realMat J.sys.T *ᵥ x = intVec ℝ J.sys.b := by
  change (∀ i, ratVec ℝ (whole (J.sys.T i)).val ⬝ᵥ x =
    ratVec ℝ (whole J.sys.b).val i) ↔ _
  simp only [real_whole, funext_iff]
  rfl

theorem real_eq (J : Center.Data) (x : Vec ℤ J.n) :
    (model J).affine (intVec ℝ x) ↔ J.sys.T *ᵥ x = J.sys.b := by
  rw [affine, ← show intVec ℝ (J.sys.T *ᵥ x) = realMat J.sys.T *ᵥ intVec ℝ x from
    MinorBounds.realVec_mulVec _ _]
  simp [intVec, funext_iff]

theorem feasible (J : Center.Data) (x : Vec ℤ J.n) :
    (model J).feasible x ↔ J.problem.Feasible x := by
  rw [Presentation.feasible, Presentation.relaxation, real_eq]
  have b : RealIntervals J.sys.lower J.sys.upper (intVec ℝ x) ↔
      Within J.sys.lower J.sys.upper x := by simp [RealIntervals, Within, intVec]
  exact and_congr (and_congr_right fun _ ↦ b) Iff.rfl

theorem height {J : Center.Data} (h : Ready D g J) : μ (model J).space ≤ D := by
  have eq : (model J).space = kernel J.sys.T := by
    change LinearMap.ker (Matrix.of fun i ↦ ratVec ℝ (whole (J.sys.T i)).val).mulVecLin = _
    simp only [real_whole]
    rfl
  have he : orthogonalSpace (columns J.sys.Tᵀ) = MinorBounds.orth (columns J.sys.Tᵀ) := by
    ext x
    rw [orthogonalSpace, Submodule.mem_iInf]
    change (∀ y : columns J.sys.Tᵀ, y.val ⬝ᵥ x = 0) ↔ ∀ y ∈ columns J.sys.Tᵀ, x ⬝ᵥ y = 0
    simp [Subtype.forall, dotProduct_comm x]
  have hd := (circuitEntries.1 _ (columns J.sys.Tᵀ) ⟨_,_,rfl⟩).1
  have pr : Cap.Presents J.sys.T (Cap.rowSpace J.sys.T) := ⟨h.full, rfl⟩
  rw [eq, ← RowBound.orthRows, ← he, ← hd, ← pr.rho_eq_mu]
  exact Cap.rho_le_iff.mpr h.cap

def request {J : Center.Data} (h : Ready D g J) : Intervals.Data false D where
  β := false
  I := model J
  D := D
  sizeBound := by simp
  ind := by intro he; contradiction
  point := by
    have hi : LinearIndependent ℝ (realMat J.sys.T).row :=
      (Distance.integer_independent ℚ J.sys.Tᵀ).mp h.full
    obtain ⟨x,hx⟩ := hi.mulVec_surjective (intVec ℝ J.sys.b)
    exact ⟨x, (affine J x).mpr hx⟩
  height := height h

theorem ray {J : Center.Data} {x d : Vec ℤ J.n} (hx : (model J).feasible x)
    (hd : LinearReply.Improving (model J).relaxation (ratVec ℝ J.c.val) (intVec ℝ d)) :
    J.sys.Recession d ∧ evaluate J.c.val d < 0 := by
  have he := hd.2 _ hx.1 1 one_pos.le
  rw [one_smul,show intVec ℝ x + intVec ℝ d = intVec ℝ (x+d) by ext; simp [intVec]] at he
  have ht := (real_eq J _).mp hx.1.1
  have ht' := (real_eq J _).mp he.1
  rw [mulVec_add,ht,add_eq_left] at ht'
  refine ⟨⟨ht',?_,?_⟩,?_⟩
  · intro j a ha
    by_contra! h
    have lt : (d j : ℝ) < 0 := by exact_mod_cast h
    have hy := hx.1.2.1 j a ha
    let s := ((x j : ℝ) - a + 1) / -(d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) (by linarith)
    have hz := (hd.2 _ hx.1 s hs).2.1 j a ha
    have eq : s * -(d j : ℝ) = (x j : ℝ) - a + 1 := div_mul_cancel₀ _ (by linarith)
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  · intro j a ha
    by_contra! h
    have lt : 0 < (d j : ℝ) := by exact_mod_cast h
    have hy := hx.1.2.2 j a ha
    let s := ((a : ℝ) - x j + 1) / (d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) lt.le
    have hz := (hd.2 _ hx.1 s hs).2.2 j a ha
    have eq : s * (d j : ℝ) = (a : ℝ) - x j + 1 := div_mul_cancel₀ _ lt.ne'
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  have e := hd.1
  rw [← Distance.cast_cost] at e
  exact_mod_cast e

theorem modelCode {J : Ω → Center.Data} (a : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (model (J i)).input) := by
  have m := a.snd.fst
  have b := a.snd.snd
  refine (Run.no E).both (a.fst.both (b.snd.fst.both (b.snd.snd.fst.both
    (b.snd.snd.snd.both (Run.both (P := fun _ _ ↦ True) ?_ (integralCode b.fst))))))
  exact m.len.vec fun _ l j ↦ integralCode ((m.pull l).get (i := fun i ↦ i.2) j)

theorem execute {J : Ω → Center.Data} (seed : Act E (fun _ ↦ Seed.seed true))
    (a : Act E (fun i ↦ (J i).input)) (t : Time E.N (fun i ↦ (J i).size))
    (h : ∀ i, Ready D g (J i)) :
    Computes E fun i ↦ Preprocessed (model (J i)) D := by
  obtain ⟨q,d,e,run⟩ := Intervals.Data.run false D
  exact subroutine (mapAct seed a fun _ u ↦ modelCode (J := J) u) t fun i ↦ run (request (h i))

end Local

end GroupOptimization.GeneralDeltaIP.Paper.S1
