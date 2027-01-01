import GeneralDeltaIP.AstraTree.Pool
import GeneralDeltaIP.AstraTree.Size
import GeneralDeltaIP.AstraBasics.Narrow

/-! # Interface equations and tests from the supplied matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

variable {n : ℕ}

def num (S : Mask n) (a : Fractions n) : Fractions n := ⟨pad S a.num,a.den,a.pos⟩

@[simp] theorem num_val (S : Mask n) (a : Fractions n) : (num S a).val = pad S a.val := by
  ext j
  by_cases h : j ∈ S <;> simp [Fractions.val, num,h]

abbrev face (J : Box) (S : J.Side) : RawBox :=
  ⟨J.N,J.I.convert.r,false,(masked S J.I.convert.mat)ᵀ,num S J.I.a,
    J.I.lower,J.I.upper,J.I.c,J.I.L⟩

theorem face_space (J : Box) (S : J.Side) : (J.face S).space = proj J.I.space S := by
  change Cap.rowSpace (masked S J.I.convert.mat)ᵀ = _
  rw [masked_space,J.I.convert_ok.2]
  rfl

theorem given (I : RawBox) : I.normal.Promised (Cap.rho I.space) I.L.m :=
  RawBox.promise ⟨Cap.rho_le_iff.mp le_rfl,le_rfl⟩

abbrev eqns (I : RawBox) : Center.Data :=
  ⟨I.n-I.convert.r,I.n,I.L,(Paper.S1.Box.data (given I)).sys,GroupConstrainedIP.Certificates.whole (-I.c)⟩

theorem kernel (I : RawBox) :
    LinearMap.ker (overQ (eqns I).sys.T).mulVecLin = I.space := by
  rw [← I.normal_space]
  exact SetLike.ext fun v ↦ (Paper.S1.Box.member (given I) v).symm

theorem in_face (J : Box) (S : J.Side) (x : J.X) :
    Aff J.I.space J.I.a.val S (intVec ℚ x) ↔
      (eqns (J.face S)).sys.T *ᵥ x = (eqns (J.face S)).sys.b := by
  have h := Paper.S1.Box.shifted (given (J.face S)) x
  conv at h => lhs; rw [RawBox.normal_space, face_space]
  change intVec ℚ x - (num S J.I.a).val ∈ _ ↔ _ at h
  rw [num_val] at h
  exact h

def Entry.code (a : J.Entry) :=
  Value.pair (.integerVector a.x) (.element J.I.L.e a.label)

def Table.code (A : J.Table) := Value.vec A.len fun i ↦ (A.row i).code
def Pool.code (P : J.Pool) :=
  Value.vec P.len fun i ↦ .pair (.bit (decide (P.live i))) (P.atRow i).code

def src (J : Box) := Value.pair J.I.input (.pair (.integerVector J.l) (.integerVector J.u))

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {M : ∀ i, (U i).Side}
  {x y : ∀ i, (U i).X} {X Y Z : ∀ i, (U i).Table} {P : ∀ i, (U i).Pool}

theorem rankCode {I : Ω → RawBox} (a : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ .idx (I i).convert.r) := (RawBox.lpCode (U := I) a).snd.snd.snd.snd.snd.fst.len

theorem eqnsCode {I : Ω → RawBox} (input : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ (eqns (I i)).input) := by
  have a := RawBox.convertCode (U := I) input
  have t := RawBox.annihilator (I := fun i ↦ (I i).normal)
    (D := fun i ↦ Cap.rho (I i).space) (g := fun i ↦ (I i).L.m) (fun i ↦ given (I i)) a
  have v := input.snd.snd.snd
  have scaled : SP E (fun i ↦ .integerMatrix (eqns (I i)).sys.T) :=
    (t.matrixScale (factors v.fst)).congr fun i ↦
      congrArg Value.mat (Paper.S1.Box.overT (given (I i))).symm
  have b := t.matrixVecZ (clearProgram v.fst)
  exact input.snd.fst.both (scaled.both (b.both (v.snd.fst.both
    (v.snd.snd.fst.both (integralCode (negProgram v.snd.snd.snd))))))

theorem padCode {n : Ω → ℕ} {S : ∀ i, Mask (n i)} {v : ∀ i, Vec ℤ (n i)}
    (h : SP E (fun i ↦ .mask (S i))) (a : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (pad (S i) (v i))) := by
  refine h.len.vector fun F p j ↦ ?_
  exact (((h.pull p).mem j).iteQ ((a.pull p).entry j) (Run.zeroQ F)).congr fun i ↦ by
    by_cases hi : i.2 ∈ S i.1 <;> simp [hi]

theorem maskCode {n r : Ω → ℕ} {S : ∀ i, Mask (n i)} {v : ∀ i, Mat ℤ (n i) (r i)}
    (h : SP E (fun i ↦ .mask (S i))) (d : SP E (fun i ↦ .idx (r i)))
    (a : SP E (fun i ↦ .integerMatrix (v i))) :
    SP E (fun i ↦ .integerMatrix (masked (S i) (v i))) := by
  refine h.len.vec fun D p j ↦ (d.pull p).vector fun F k t ↦ ?_
  have v := ((a.pull p).line j).pull k
  exact ((((h.pull p).mem j).pull k).iteQ (v.entry t) (Run.zeroQ F)).congr fun i ↦ by
    by_cases hi : i.1.2 ∈ S i.1.1 <;> simp [hi,masked]

theorem faceCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ .mask (M i))) :
    SP E (fun i ↦ ((U i).face (M i)).input) := by
  have r := rankCode (I := fun i ↦ (U i).I) a
  have m := maskCode h r (RawBox.convertCode (U := fun i ↦ (U i).I) a)
  have b := a.snd.snd.snd
  exact a.fst.both (a.snd.fst.both (((Run.no E).both (m.transposed r)).both
    (((padCode h b.fst.fst).both b.fst.snd).both b.snd)))

theorem affCode (a : SP E (fun i ↦ (U i).I.input)) (h : SP E (fun i ↦ .mask (M i)))
    (z : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide (Aff (U i).I.space (U i).I.a.val (M i) (intVec ℚ (x i))))) := by
  have p := (eqnsCode (I := fun i ↦ (U i).face (M i)) (faceCode (U := U) a h)).snd
  exact ((p.fst.matrixVecZ z).heightsEq p.snd.fst).iff fun i ↦ (in_face ..).symm

theorem keyCode (a : SP E (fun i ↦ (U i).I.input))
    {v w : ∀ i, (U i).Entry} (s : SP E (fun i ↦ (v i).code)) (t : SP E (fun i ↦ (w i).code))
    : SP E (fun i ↦ .bit (decide (Same (U i).I.space (v i).x (w i).x ∧ (v i).label = (w i).label))) := by
  have q := (eqnsCode (I := fun i ↦ (U i).I) a).snd.fst
  exact (((q.matrixVecZ s.fst).heightsEq (q.matrixVecZ t.fst)).conj
    (s.snd.elementEq t.snd)).iff fun i ↦ and_congr (same_equations (kernel (U i).I)).symm Iff.rfl

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
