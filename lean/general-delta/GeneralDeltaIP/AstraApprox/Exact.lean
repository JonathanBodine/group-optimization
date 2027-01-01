import GeneralDeltaIP.AstraApprox.Units
import GeneralDeltaIP.AstraApprox.Signs
import GeneralDeltaIP.Paper2.TUPivots

/-! # A strongly polynomial exact-pair test without a cap promise -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open OddPivot Binary Cap Saturation

variable {r n m D : ℕ} {H : Polyhedra.Mat ℤ r n} {I : Fin r → Fin n}


open GroupConstrainedIP.Certificates TrimodularIP.Program DisplayTree
open private pivotCode pivot_iff pivot ternary ternaryCode equalCode
  from GeneralDeltaIP.DisplayUnit.Results
open private inclusionCode from GeneralDeltaIP.RegularEnforce.Coverage

variable {Ω : Type} {E : Env Ω} {r n m : Ω → ℕ}
  {A : ∀ i, Polyhedra.Mat ℤ (r i) (n i)} {T : ∀ i, Polyhedra.Mat ℤ (m i) (n i)}

theorem tuCheck (src : Act E (fun i ↦ RecoverRegular.capSource (A i)))
    (h : ∀ i j k, Polyhedra.Ternary (A i j k)) :
    Act E (fun i ↦ .bit (decide (A i).IsTotallyUnimodular)) := by
  obtain ⟨p,d,e,run⟩ := Paper.S2.tuWithMinor.1
  have t : Time E.N (fun i ↦ r i + n i) :=
    (wordBound src).mono fun i ↦ by
      simp [RecoverRegular.capSource,input,Value.words,Value.integerMatrix]
      omega
  obtain ⟨_,z,v⟩ := subroutine (P := fun i ↦ Paper.S2.Minor.verdict (A i)) src t
    (fun i ↦ run (A i) (h i))
  choose b R C eq law _ using v
  have out := actCongr z eq
  refine actCongr out.fst fun i ↦ congrArg Value.bit ?_
  exact Bool.eq_iff_iff.mpr ((law i).trans decide_eq_true_iff.symm)

theorem isOne (src : Act E (fun i ↦ RecoverRegular.capSource (A i))) :
    Act E (fun i ↦ .bit (decide (rho (Cap.rowSpace (A i)) = 1))) := by
  have p : Act E (fun i ↦ .mat (pivot (A i))) :=
    mapAct src.fst src.snd fun _ d ↦ pivotCode (H := A) d
  have a : Act E (fun i ↦ .integerMatrix ((pivot (A i)).map ternary)) :=
    mapAct src.fst p fun _ d ↦ ternaryCode d
  have b := tuCheck (A := fun i ↦ (pivot (A i)).map ternary)
    (src.fst.pair (src.snd.fst.pair a)) (fun i j k ↦ by
      simp only [Matrix.map_apply,ternary]; split_ifs <;> simp [Polyhedra.Ternary])
  refine mapAct src.fst ((a.pair p).pair b) fun _ d ↦ ?_
  exact ((equalCode (M := fun i ↦ overQ ((pivot (A i)).map ternary)) d.fst.fst
    d.fst.snd).conj d.snd).iff fun i ↦ (pivot_iff (A i)).symm

theorem decidePair (src : Act E (fun i ↦ signData (A i) (T i))) (tu : ∀ i, (T i).IsTotallyUnimodular) :
    Act E (fun i ↦ .bit (decide (rho (Cap.rowSpace (A i)) = 1 ∧
      modTwo (Cap.rowSpace (A i)) = Binary.rowSpace (T i)))) := by
  have e := isOne (A := A) (src.fst.pair (src.snd.fst.pair src.snd.snd.fst))
  refine mapAct src.fst (src.snd.pair e) fun _ data ↦ ?_
  apply data.snd.branchOn
  · intro F h
    let p := fun i : {i // rho (Cap.rowSpace (A i)) = 1} ↦ A i.val
    let q := fun i : {i // rho (Cap.rowSpace (A i)) = 1} ↦ T i.val
    have v := data.fst.pull h
    obtain ⟨B,b,u⟩ := RecoverRegular.saturatedCode 1 (H := p)
      (v.fst.both v.snd.fst) (fun i ↦ rho_le_iff.mp i.property.le)
    obtain ⟨C,c,w⟩ := RecoverRegular.saturatedCode 1 (H := q)
      (v.fst.both v.snd.snd) (fun i ↦ (tu_lift (tu i.val)).1)
    have first := BinaryCode.tableCode v.fst b
    have second := BinaryCode.tableCode v.fst c
    refine ((inclusionCode second first).conj (inclusionCode first second)).iff fun i ↦ ?_
    rw [← le_antisymm_iff,(BinaryCode.sweep _).2,(BinaryCode.sweep _).2,u,w,(tu_lift (tu i.val)).2]
    exact (and_iff_right i.2).symm
  intro F _
  exact (Run.no F).congr fun i ↦ by
    symm
    exact congrArg Value.bit (decide_eq_false fun u ↦ i.property u.1)

structure ExactInput where
  n : ℕ
  m : ℕ
  r : ℕ
  T : Polyhedra.Mat ℤ m n
  Q : Polyhedra.Mat ℤ r n
  ok : Q.IsTotallyUnimodular

namespace ExactInput

def dim (i : ExactInput) := i.n + i.m + i.r
def src (i : ExactInput) := signData i.T i.Q

theorem words : Time dim (fun i ↦ i.src.words) := by
  have n : Time dim ExactInput.n := Small.base.mono fun i ↦ by unfold dim; omega
  have m : Time dim ExactInput.m := Small.base.mono fun i ↦ by unfold dim; omega
  have r : Time dim ExactInput.r := Small.base.mono fun i ↦ by unfold dim; omega
  have row := (n.add n).add (.const 1)
  have mat := fun {p} (h : Time dim p) ↦ ((h.mul row).add h).add (.const 1)
  have pair := fun {p q} (h : Time dim p) (k : Time dim q) ↦ (h.add k).add (.const 1)
  simp only [src,signData,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact pair (.const (Value.pair (.idx 1) (.rat 1)).words) (pair (n.add (.const 1))
    (pair (mat m) (mat r)))

end ExactInput

theorem exactDecision : ExactDecision := by
  let Ω := ExactInput
  let N : Ω → ℕ := fun i ↦ i.dim
  let src : Ω → Value := fun i ↦ i.src
  have hw : Time N (fun i ↦ (src i).words) := ExactInput.words
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have code := decidePair (A := ExactInput.T) (T := ExactInput.Q)
    arg (fun i ↦ i.ok)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i y ↦ y = .bit (decide (rho (Cap.rowSpace i.T) = 1 ∧
      modTwo (Cap.rowSpace i.T) = Binary.rowSpace i.Q))) code (fun _ ↦ rfl)
  exact ⟨q,d,e,fun H T p ↦ run ⟨_,_,_,H,T,p⟩⟩

theorem capOneFacts : CapOneFacts := ⟨oneCharts,oneMinors,exactDecision⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx
