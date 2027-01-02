import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularEncoding

/-! # Choosing which shore to compress -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

variable {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {b h : ℕ}
    {A B C : ∀ i, Mat (n i)} {Y S : ∀ i, Finset (Fin (n i))}

private theorem upperTest (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i))) :
    Binary src (fun i ↦ .bit (decide (Regular (upper (space (A i)) (S i))))) :=
  (regularBinary arg (upBinary arg mask)).congr fun i ↦ by rw [(shoreMatrices _ _).1]

private theorem useCut (take : (
    ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {A : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ .mask (S i)) →
      (∀ i, stuck (space (A i)) b) → (∀ i, least (space (A i)) (S i)) →
      (∀ i, ¬ Regular (upper (space (A i)) (S i)ᶜ)) →
      BitRun src (fun i ↦ hop (space (A i)) b h)))
    (arg : Binary src (fun i ↦ SignTable.source (A i)))
    (mask : Binary src (fun i ↦ .mask (S i)))
    (pre : ∀ i, stuck (space (A i)) b) (hl : ∀ i, least (space (A i)) (S i)) :
    Procedure src (fun i ↦ hop (space (A i)) b h) := by
  let D := fun i ↦ Regular (upper (space (A i)) (S i))
  have other := flipMask arg mask
  refine Procedure.branch (C := D) (upperTest arg mask) ?_ ?_
  · let l := fun i : {i // D i} ↦ i.val
    let E := fun i ↦ Regular (upper (space (A (l i))) (S (l i))ᶜ)
    refine Procedure.branch (C := E) ((upperTest arg other).pull l) ?_ ?_
    · have mat := combineBinary arg (upBinary arg mask) (upBinary arg other)
      let g := fun i : {i // E i} ↦ l i.val
      exact finishHop (arg.pull g) (mat.pull g)
        fun i ↦ directApprox (hl (g i)).1.1 i.val.property i.property
    let g := fun i : {i // ¬ E i} ↦ l i.val
    exact take (arg.pull g).finish (mask.pull g).finish (fun i ↦ pre (g i)) (fun i ↦ hl (g i)) (fun i ↦ i.property)
  let l := fun i : {i // ¬ D i} ↦ i.val
  exact take (arg.pull l).finish (other.pull l).finish (fun i ↦ pre (l i)) (fun i ↦ least_compl (hl (l i)))
    fun i ↦ by rw [compl_compl]; exact i.property

private theorem unpack {n : ℕ} {U : Space n} {v : Value}
    (r : permitted U b)
    (ans : ((¬ ∃ S, small U S) ∧ v = noResult) ∨ ∃ S, least U S ∧ v = withResult (.mask S)) :
    ∃ (ok : Bool) (z : Value), v = .pair (.bit ok) z ∧
      (ok = false → ¬ regularCost U ≤ b+1) ∧
      (ok = true → ∃ S, least U S ∧ z = .mask S) := by
  rcases ans with ⟨no,rfl⟩|⟨S,good,rfl⟩
  · refine ⟨false,_,rfl,?_,fun h ↦ by contradiction⟩
    intro _ cost
    obtain ⟨W,reg,eq⟩ := exists_min_cost U
    exact r.2 ((minTransfer r.1 reg (eq.trans_le cost)).2 no)
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨S,good,rfl⟩⟩

theorem takeLeastOfCut (take : (
    ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {A : ∀ i, Mat (n i)} {S : ∀ i, Finset (Fin (n i))},
      BitData src (fun i ↦ SignTable.source (A i)) → BitData src (fun i ↦ .mask (S i)) →
      (∀ i, stuck (space (A i)) b) → (∀ i, least (space (A i)) (S i)) →
      (∀ i, ¬ Regular (upper (space (A i)) (S i)ᶜ)) →
      BitRun src (fun i ↦ hop (space (A i)) b h))) :
    ∀ {b h : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
      {A : ∀ i, Mat (n i)},
      BitData src (fun i ↦ SignTable.source (A i)) →
      (∀ i, permitted (space (A i)) b) →
      BitRun src (fun i ↦ hop (space (A i)) b h) := by
  intro b h Ω src n A input pre
  have arg := bitData_iff.mp input
  obtain ⟨v,out,ok⟩ := Procedure.iff_binary.mp (minCut input)
  choose t z eq fail got using fun i ↦ unpack (pre i) (ok i)
  have val := out.congr eq
  refine Procedure.branch (C := fun i ↦ t i = true) (val.fst.congr fun _ ↦ by simp) ?_ ?_
  · let l := fun i : {i // t i = true} ↦ i.val
    choose S good enc using fun i : {i // t i = true} ↦ got i.val i.property
    exact useCut take (arg.pull l) ((val.snd.pull l).congr enc) (fun i ↦ (pre (l i)).1) good
  exact rejectHop (arg.pull Subtype.val) fun i ↦ fail _ (Bool.eq_false_iff.mpr i.property)

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
