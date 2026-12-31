import GeneralDeltaIP.Window.Active
import GeneralDeltaIP.Program.IntegralInput
import TrimodularIP.Timing.Empty

/-!
# Native-input preprocessing for arbitrary fixed Δ

Branch on the column count before constructing the arithmetic unit.
With no columns the only candidate is the empty vector. With columns,
full rank permits construction of the unit from a nonzero matrix entry.
The proof uses the literal-free scan of TrimodularIP.Timing.Empty.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Δ : ℕ}

theorem emptyAct (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, (I i).n = 0) :
    Computes E (fun i ↦ Reply (I i) Δ) := by
  let C := fun i ↦ ∀ j, 0 ≤ (I i).b j
  have ht := nonnegativeAct (b := fun i ↦ (I i).b) arg.snd.fst
  have hz (i) (x : Vec ℤ (I i).n) : x = 0 := by
    ext j
    have := j.isLt
    have := hn i
    omega
  have he : Act E (fun i ↦ .integerVector (0 : Vec ℤ (I i).n)) :=
    actCongr arg.snd.snd (fun i ↦ congrArg Value.integerVector (hz i _))
  refine branchAct (C := C) ht ?_ ?_
  · have hc := actOn he C
    have no := hc.len.bool false
    have out := no.pair ((hc.len.bool true).pair (no.pair hc))
    refine ⟨_,out,fun i ↦ .inl ⟨.optimal 0,rfl,⟨?_,?_⟩,.inl (hn i.val)⟩⟩
    · have hb : 0 ≤ (I i.val).b := i.2
      simpa only [mulVec_zero] using hb
    intro x _
    rw [hz i.val x]
  have no := (actOn he (fun i ↦ ¬ C i)).len.bool false
  refine ⟨_,no.pair (no.pair no),fun i ↦ .inl ⟨.infeasible,rfl,fun x hx ↦ i.2 ?_,.inr rfl⟩⟩
  rwa [hz i.val x,mulVec_zero] at hx

theorem positiveAct (hΔ : 1 ≤ Δ) (arg : Act E (fun i ↦ (I i).input))
    (hI : ∀ i, (I i).Promised Δ) (hn : ∀ i, 0 < (I i).n) :
    Computes E (fun i ↦ Reply (I i) Δ) := by
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (hI i).1) hn
  obtain ⟨x,hx,hp⟩ := prepareAct (I := I) hΔ u arg hI
  choose y z eq using fun i ↦ (hp i).status_eq
  let C := fun i ↦ status (x i) = 0
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    mapAct u (actCongr hx eq) fun D h ↦ h.fst.fst.eq (Run.zero D)
  refine branchAct (C := C) test ?_ ?_
  · have no := (actOn arg.snd.snd.len C).bool false
    exact ⟨_,no.pair (no.pair no),fun i ↦ .inl
      ⟨.infeasible,rfl,(hp i.val).inactive i.2,.inr rfl⟩⟩
  let N := fun i ↦ ¬ C i
  obtain ⟨Q,hq,ok⟩ := activeAct (I := fun i : {i // N i} ↦ I i.val)
    (actOn u N) (actOn arg N) (actOn hx N) (fun i ↦ hp i.val) (fun i ↦ i.2)
  have yes := (actOn arg.snd.snd.len N).bool true
  exact ⟨_,yes.pair hq,fun i ↦ .inr ⟨Q i,rfl,ok i,hn i.val⟩⟩

theorem compute (hΔ : 1 ≤ Δ) (arg : Act E (fun i ↦ (I i).input))
    (hI : ∀ i, (I i).Promised Δ) : Computes E (fun i ↦ Reply (I i) Δ) := by
  let C := fun i ↦ (I i).n = 0
  refine branchAct (C := C) arg.snd.snd.len.empty ?_ ?_
  · exact emptyAct (I := fun i : {i // C i} ↦ I i.val) (actOn arg C) (fun i ↦ i.2)
  exact positiveAct (I := fun i : {i // ¬ C i} ↦ I i.val) hΔ (actOn arg (fun i ↦ ¬ C i))
    (fun i ↦ hI i.val) (fun i ↦ Nat.pos_of_ne_zero i.2)

theorem preprocessing (hΔ : 1 ≤ Δ) : Preprocessing Δ := by
  let S := {I : Instance // I.Promised Δ}
  let N := fun i : S ↦ i.val.m + i.val.n
  let src := fun i : S ↦ i.val.input
  have hw : Time N (fun i ↦ (src i).words) := Program.inputWords.pull (fun i : S ↦ i.val)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,hout,ok⟩ := compute (I := fun i : S ↦ i.val) hΔ arg (fun i ↦ i.property)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i ↦ Reply i.val Δ) hout ok
  exact ⟨q,d,e,fun I hI ↦ run ⟨I,hI⟩⟩

end GroupOptimization.GeneralDeltaIP.Window
