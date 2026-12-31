import GeneralDeltaChallenges.PortRules
import GeneralDeltaIP.SignEquations.Results
import GeneralDeltaIP.SignEquationsCode.Results
import GeneralDeltaIP.BinaryAffine.Results

/-! # Reading and solving two simultaneous tables of relative signs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset OddPivot GroupSFM GroupSFM.Machine SignTable
open scoped Classical

private theorem entryCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {I : ∀ i, Fin (r i) → Fin (n i)}
    {A B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    {a b : ∀ i, Fin (n i)} (ids : SP E (fun i ↦ indices (I i)))
    (left : SP E (fun i ↦ matrix (A i))) (right : SP E (fun i ↦ matrix (B i)))
    (x : SP E (fun i ↦ .idx (a i).val)) (y : SP E (fun i ↦ .idx (b i).val)) (t : ZMod 2) :
    SP E (fun i ↦ .bit (decide (rules (I i) (A i) (B i) (a i) (b i) t))) := by
  refine (ids.len.all (R := fun i j ↦ I i j = a i →
    B i j (b i) = if t = 0 then A i j (b i) else -A i j (b i)) ?_).iff fun _ ↦ Iff.rfl
  intro _ l j
  have id := (ids.pull l).get (i := fun i ↦ i.2) j
  have test := id.eq (x.pull l)
  have u := ((left.pull l).get (i := fun i ↦ i.2) j).entry (y.pull l)
  have v := ((right.pull l).get (i := fun i ↦ i.2) j).entry (y.pull l)
  by_cases h : t = 0
  · exact (test.neg.disj (v.eqQ u)).iff fun _ ↦ by simp [h,Fin.ext_iff,or_iff_not_imp_left]
  exact (test.neg.disj (v.eqQ u.negQ)).iff fun _ ↦ by simp [h,Fin.ext_iff,or_iff_not_imp_left]

theorem ruleCode : RuleCode := by
  intro Ω E r n I A B dim ids left right
  refine dim.vec fun _ l x ↦ (dim.pull l).vec fun _ m y ↦ ?_
  have get := entryCode (a := fun i ↦ i.1.2) (b := fun i ↦ i.2)
    (ids.pull (m.trans l)) (left.pull (m.trans l)) (right.pull (m.trans l)) (x.pull m) y
  exact (get 0).both (get 1)

private def joint {n : ℕ} (T U : labels n) : labels n := fun a b t ↦ T a b t ∧ U a b t

private theorem joint_iff {n : ℕ} (T U : labels n) (x : Fin n → ZMod 2) :
    Admits univ (joint T U) x ↔ Admits univ T x ∧ Admits univ U x := by
  constructor
  · intro h
    exact ⟨fun a ha b hb ne ↦ (h a ha b hb ne).1,fun a ha b hb ne ↦ (h a ha b hb ne).2⟩
  rintro ⟨left,right⟩ a ha b hb ne
  exact ⟨left a ha b hb ne,right a ha b hb ne⟩

private theorem jointCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {T U : ∀ i, labels (n i)} (dim : SP E (fun i ↦ .idx (n i)))
    (left : SP E (fun i ↦ results (T i))) (right : SP E (fun i ↦ results (U i))) :
    SP E (fun i ↦ results (joint (T i) (U i))) := by
  refine dim.vec fun _ l j ↦ (dim.pull l).vec fun _ m k ↦ ?_
  have u := (((left.pull l).get (i := fun i ↦ i.2) j).pull m).get (i := fun i ↦ i.2) k
  have v := (((right.pull l).get (i := fun i ↦ i.2) j).pull m).get (i := fun i ↦ i.2) k
  apply Run.both
  · exact (u.fst.conj v.fst).iff fun _ ↦ Iff.rfl
  exact (u.snd.conj v.snd).iff fun _ ↦ Iff.rfl

theorem equationCode : EquationCode := by
  intro Ω E n T U dim left right ex
  let both := fun i ↦ joint (T i) (U i)
  let x := fun i ↦ BinaryCode.solution (equations univ (both i))
  let X := fun i ↦ {a | x i a ≠ 0}
  have mask : SP E (fun i ↦ marks (univ : Finset (Fin (n i)))) :=
    dim.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have data := equationsCode (T := both) mask (jointCode dim left right)
  have bits : SP E (fun i ↦ BinaryCode.vector (x i)) := BinaryCode.affineCode dim data
  refine ⟨X,?_,fun i ↦ ?_⟩
  · refine dim.mask fun _ l j ↦ ?_
    exact ((bits.pull l).get (i := fun i ↦ i.2) j).iff fun _ ↦ by simp [X]
  obtain ⟨Y,hY⟩ := ex i
  have valid := (joint_iff _ _ _).mpr hY
  have rule := equations_ok univ (both i) ⟨tag Y,valid⟩
  have eq : tag (X i) = x i := by
    funext a
    by_cases h : x i a = 0
    · simp [tag,X,h]
    have one : x i a = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
    simp [tag,X,one]
  rw [eq,← joint_iff]
  exact (rule _).mpr (BinaryCode.affine _ ⟨tag Y,(rule _).mp valid⟩)

end GroupOptimization.GeneralDeltaIP.PortSign
