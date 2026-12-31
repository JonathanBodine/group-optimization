import GeneralDeltaIP.FlowPrivate.Exchange
import GeneralDeltaIP.PortReaderCode.Solve
import GeneralDeltaIP.PairPricing.Check
import GeneralDeltaIP.RegularBase.Base

/-! # Regular pricing with redundant equations and a consistency check -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


open IP TrimodularIP.Margin Certificates Polyhedra
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated
open private transfer from GeneralDeltaIP.PortReaderCode.Solve

namespace Query

variable {g : ℕ} {J : Base}

private def basis (J : Base) : Base :=
  ⟨J.n, (overQ J.T).rank, independent J.T, J.f ∘ Greedy.order (overQ J.T) ∅ rfl,
    J.L, J.extra⟩

private theorem ready (tu : J.T.IsTotallyUnimodular) (ord : J.L.m ≤ g) :
    (basis J).Ready regularDisplay 1 g := by
  have cap : Cap.rho (Cap.rowSpace (independent J.T)) ≤ 1 := by
    rw [(sameRows _).2]
    exact Cap.rho_le_iff.mpr (Binary.tu_lift tu).1
  exact ⟨(sameRows _).1,cap,ord,cap⟩

private theorem relax {I : Gain.Box J.n} {x : Fin J.n → ℤ} (h : J.feasible I x) :
    (basis J).feasible I x :=
  ⟨h.1,funext (fun i ↦ congrFun h.2.1 (Greedy.order (overQ J.T) ∅ rfl i)),h.2.2⟩

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base}
   {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}

private theorem basisCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ (basis (J i)).input (I i) (c i)) := by
  refine Binary.map arg.fst arg fun E v ↦ ?_
  have mat : SP E (fun i ↦ .mat (overQ (J i).T)) := v.snd.fst.fst
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have rhs : SP E (fun i ↦ .integerVector (basis (J i)).f) := by
    refine ids.len.vector fun _ l j ↦ ?_
    exact (v.snd.fst.snd.pull l).get (i := fun i ↦ Greedy.order (overQ (J i.1).T) ∅ rfl i.2)
      ((ids.pull l).get (i := fun i ↦ i.2) j)
  exact v.fst.both (((mat.pickRows ids).both rhs).both v.snd.snd)

theorem solve (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (tu : ∀ i, (J i).T.IsTotallyUnimodular) (ord : ∀ i, (J i).L.m ≤ g) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  have call : Procedure src (fun i ↦ (basis (J i)).optimal (I i) (c i)) := by
    obtain ⟨q,d,e,run⟩ := regularBase 1 g
    exact Procedure.pre ⟨q,d,e,fun i ↦ run _ (ready (tu i) (ord i)) (I i) (c i)⟩
      (basisCode (J := J) (I := I) (c := c) arg)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  refine StepCode.dispatch (Y := fun i ↦ Fin (J i).n → ℤ) (pack := fun _ ↦ Value.integerVector)
    call ?_ ?_
  · intro Ξ π x word hx
    have test := Duo.checkCode (J := fun i ↦ J (π i)) (I := fun i ↦ I (π i))
      (c := fun i ↦ c (π i)) (x := x) (arg.pull π) word
    refine Procedure.branch test ?_ ?_
    · refine (((yes.pull π).pair word).pull Subtype.val).result fun i ↦ ?_
      have ok := (hx i.val).1
      exact .inr ⟨x i.val,rfl,⟨ok.1,i.property,ok.2.2⟩,fun y hy ↦ (hx i.val).2 y (relax hy)⟩
    refine ((empty.pull π).pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy⟩
    exact i.property ((transfer (H := (J (π i.val)).T) ((hx i.val).1.2.1.trans
      (relax hy).2.1.symm)).trans hy.2.1)
  intro Ξ π bad
  exact (empty.pull π).result fun i ↦ .inl ⟨rfl,fun ⟨y,h⟩ ↦ bad i ⟨y,relax h⟩⟩

end Query
end GroupOptimization.GeneralDeltaIP.FlowPrivate
