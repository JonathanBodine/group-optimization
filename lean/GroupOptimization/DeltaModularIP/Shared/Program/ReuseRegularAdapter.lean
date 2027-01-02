import GroupOptimization.DeltaModularIP.Shared.Instance.Contract
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import TrimodularIP.RecoveryCode.Start
import TrimodularIP.Timing.Empty

/-! # The literal-free adapter for integral objectives

For a nonempty objective the first column of a full-rank matrix supplies
a nonzero register. Use the discrete search of the trimodular recovery
algorithm, with only column independence as a hypothesis. For zero columns
the empty objective itself supplies the empty denominator array.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Program

open Matrix Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance}

/-- A full-column-rank matrix with at least one column has a nonzero entry
in that column. There is no lower bound on the number of nonzero rows. -/
theorem exists_reading (J : Instance) (hr : (overQ J.A).rank = J.n) (j : Fin J.n) :
    ∃ i, J.A i j ≠ 0 := by
  have hi : LinearIndependent ℚ (overQ J.A).col := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_cols,
      hr,Fintype.card_fin]
  by_contra! he
  exact hi.ne_zero j (by ext i; simp [overQ,he])

/-- The index unit comes from an array length. The numerical unit is obtained
by dividing a nonzero entry by itself, as in `Recovery.matrixSeed`. -/
theorem matrixSeed (hr : ∀ i, (overQ (I i).A).rank = (I i).n) (hn : ∀ i, 0 < (I i).n)
    (ha : Seed.SP E (fun i ↦ .integerMatrix (I i).A)) :
    Seed.SP E (fun _ ↦ Seed.seed true) := by
  let j := fun i ↦ (⟨0,hn i⟩ : Fin (I i).n)
  have ex := fun i ↦ exists_reading (I i) (hr i) (j i)
  have hi := ha.len.selectIndex (R := fun i r ↦ (I i).A r (j i) ≠ 0) ex (by
    intro D t ht
    have val := ((ha.pull t).get (i := fun u ↦ u.2) ht).get
      (i := fun u ↦ j u.1) (Seed.Run.zero D)
    exact (val.eqQ (val.subQ val)).neg.iff fun _ ↦ by simp)
  have v := (ha.get (i := fun i ↦ Machine.pick (ex i)) hi).get (i := j) (Seed.Run.zero E)
  have ne (i) : ((I i).A (Machine.pick (ex i)) (j i) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (ex i))
  exact (Seed.Run.one E).both ((v.divQ v ne).congr fun i ↦ by simp [div_self (ne i)])

/-- Produce the register and index units from an unaugmented nonempty input. -/
theorem seedOfFull (arg : Act E (fun i ↦ (I i).input))
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n) (hn : ∀ i, 0 < (I i).n) :
    Act E (fun _ ↦ Seed.seed true) :=
  TrimodularIP.UnitBox.Recovery.discrete arg.fst arg.snd.snd hn fun _ a ↦
    matrixSeed (I := I) hr hn a

/-- Recode the objective in the format of the trimodular problem. There is
no extra field in the input and this procedure charges for the conversion. -/
theorem rationalInput (arg : Act E (fun i ↦ (I i).input))
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n) :
    Act E (fun i ↦ (I i).toRational.input) := by
  refine arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair ?_))
  refine arg.snd.snd.len.byZero ?_ ?_
  · refine actCongr (actOn arg.snd.snd (fun i ↦ (I i).n = 0)) fun i ↦ ?_
    congr 1
    funext j
    have h := i.property
    have := j.isLt
    omega
  · have a := actOn arg (fun i ↦ ¬(I i).n = 0)
    have u := seedOfFull (I := fun i : {i // ¬(I i).n = 0} ↦ I i.val) a (fun i ↦ hr i.val)
      (fun i ↦ Nat.pos_of_ne_zero i.property)
    refine mapAct u a.snd.snd.len fun _ size ↦ ?_
    exact size.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp

/-- Any rational solver on a class containing the converted instances gives
an integer solver with the same input promise. The conversion, the call and
the size of the new representation are all included in the bounds. -/
theorem of_rational {P : Instance → Prop} {Q : TrimodularIP.Instance → Prop}
    (solve : SolvesRationalOn Q)
    (full : ∀ J, P J → (overQ J.A).rank = J.n)
    (incl : ∀ J, P J → Q J.toRational) : SolvesOn P := by
  obtain ⟨q,d,e,run⟩ := solve
  apply finish
  intro Ω E I arg h
  have data := rationalInput (I := I) arg (fun i ↦ full _ (h i))
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  obtain ⟨out,hout,ok⟩ := subroutine data dim fun i ↦ run _ (incl _ (h i))
  refine ⟨out,hout,fun i ↦ ?_⟩
  obtain ⟨a,enc,valid⟩ := ok i
  exact ⟨a,enc,((I i).correct_toRational a).mp valid⟩

end GroupOptimization.DeltaModularIP.Shared.Program

end

/-! # From labelled minimization to ordinary maximization

The only labels belong to the one-element group. The machine constructs the
group table, reverses the objective by negating its numerators, and charges
the extra unit in the dimension sum. For zero columns the direct scan of
the right-hand side avoids having to create a numerical unit.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Program

open Matrix IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program TrimodularIP.Lineality

/-- No equations, coordinate bounds or nontrivial group constraints. -/
def labelled (I : TrimodularIP.Instance) : StrictIP.Data :=
  ⟨I.m,I.n,unit I.n,I.A,I.b,reverseCost I.c⟩

variable {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}

/-- Assemble the input of Paper II, equation (1.2), from rational data.
The positive denominator at the first column provides the machine unit. -/
theorem labelled_input (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, 0 < (I i).n) :
    Act E (fun i ↦ (labelled (I i)).input) := by
  have hc := arg.snd.snd
  have u := seedOfFractions (w := fun i ↦ (I i).c) hc hn
  refine (labels u hc.fst.len).pair (arg.fst.pair (arg.snd.fst.pair ?_))
  refine mapAct u hc fun _ h ↦ ?_
  exact (negProgram h.fst).both h.snd

/-- No group program is invoked for the empty objective, so this case works
even when the three input arrays are all empty. -/
theorem empty_max (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, (I i).n = 0) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  obtain ⟨out,hout,ok⟩ := TrimodularIP.Short.Translation.emptyAct (I := I) arg hn
  refine ⟨out,hout,fun i ↦ ?_⟩
  obtain ⟨a,enc,valid⟩ := ok i
  refine ⟨a,enc,(correct_reverse _ _).mp ?_⟩
  have he : reverseCost (I i).c = (I i).c := by
    have hnum : -(I i).c.num = (I i).c.num := by
      ext j
      have := j.isLt
      have := hn i
      omega
    simp [reverseCost,hnum]
  rw [he]
  exact valid

end GroupOptimization.DeltaModularIP.Shared.Program

end
