import GeneralDeltaIP.GuideCopies.Results
import GeneralDeltaIP.GuideCall.Results
import GeneralDeltaIP.Encoding.Active

/-!
# Solving the active branch with a comparison on the input rows

Use the same pivot, table, repeated bit blocks and price compression as
in the one-query reduction. Replicate the comparison on the identical
blocks. Only the compressed binary instance enters the inner time bound.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.KernelGuide

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program Pricing
open scoped Classical

variable {Δ k a : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {h : Ω → ℕ} {T : ∀ i, Matrix (Fin (h i)) (Fin (I i).m) ℤ}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem active (solve : GuidedAt Δ Δ k a) (arg : Act E (fun i ↦ (I i).input))
    (mat : Act E (fun i ↦ .integerMatrix (T i)))
    (q : Act E (fun i ↦ (Q i).input)) (hI : ∀ i, (I i).Promised Δ)
    (g : ∀ i, KernelGuide k a (I i) (T i)) (hn : ∀ i, 0 < (I i).n)
    (hq : ∀ i, (Q i).Valid) :
    Computes E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  let F := fun i ↦ Pivot.data (hI i)
  have hF : ∀ i, (F i).Valid Δ := fun i ↦ Pivot.valid (hI i)
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (hI i).1) hn
  have fp := Pivot.matrixAct (I := I) u arg.fst hI
  have n := arg.snd.snd.len
  obtain ⟨R, t, ht⟩ := Pivot.Data.tableAct (F := F) u n fp hF
  let J := fun i ↦ (F i).binary (R i) (Q i)
  have valid : ∀ i, Eligible Δ Δ k (J i) := fun i ↦
    (F i).binary_eligible (hF i) (ht i) (hI i) (g i).binaryDistance (Q i)
  have msg := Pivot.Data.binaryAct (Q := Q) (R := R) (F := F) u fp hF t q
  have budget := Pivot.Data.binaryTime (F := F) (R := R) (Q := Q)
    (indexBound arg.fst.len) (indexBound n) hF ht hq
  have copied := guideAct (T := T)
    (w := fun i ↦ GeneralDeltaIP.Lattice.width (Q i).lower (Q i).upper)
    u q.snd.snd.snd.snd.snd mat
  obtain ⟨_,rv,hv⟩ := solve.call (J := fun i ↦ compress (J i)) (compressAct (J := J) msg)
    copied (fun i ↦ (g i).guided (hF i) (ht i) (hI i) (Q i)) (compressTime (J := J) budget)
  obtain ⟨_,hout,ok⟩ := Pivot.Data.restoreAct (F := F) (R := R) (Q := Q)
    u fp hF ht q hq valid rv hv
  choose x enc best using ok
  have src := n.pair ((actCongr hout enc).pair q.snd.fst)
  have sol := mapAct u src fun _ input ↦
    Window.Query.recoverCode (Q := Q) (a := x) input.fst input.snd.fst input.snd.snd
  exact ⟨_,sol,fun i ↦ ⟨_,rfl,(hq i).correct (best i)⟩⟩

theorem execute (hΔ : 1 ≤ Δ) (solve : GuidedAt Δ Δ k a)
    (arg : Act E (fun i ↦ (I i).input)) (mat : Act E (fun i ↦ .integerMatrix (T i)))
    (hI : ∀ i, (I i).Promised Δ) (g : ∀ i, KernelGuide k a (I i) (T i)) :
    Computes E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  obtain ⟨x,hx,hp⟩ := Window.compute (I := I) hΔ arg hI
  choose y eq cont done using fun i ↦ Window.splitReply (hp i)
  have out := actCongr hx eq
  let C := fun i ↦ Window.hasBox (x i)
  refine branchAct (C := C) out.fst ?_ ?_
  · choose Q enc valid hn using fun i : {i // C i} ↦ cont i.val i.property
    exact active (Q := Q) (T := fun i ↦ T i.val) solve (actOn arg C) (actOn mat C)
      (actCongr (actOn out.snd C) enc) (fun i ↦ hI i.val) (fun i ↦ g i.val) hn valid
  exact ⟨_,actOn out.snd (fun i ↦ ¬ C i),fun i ↦ done i.val i.property⟩

end GroupOptimization.GeneralDeltaIP.KernelGuide
