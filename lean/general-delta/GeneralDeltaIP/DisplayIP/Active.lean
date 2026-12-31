import GeneralDeltaChallenges.DisplayIP
import GeneralDeltaIP.ExtraCall.Results
import GeneralDeltaIP.Encoding.Active
import GeneralDeltaIP.Pricing.ReplicateIndex

/-! # Carrying a supplied display through the binary query

The pricing program receives the original display together with the
coordinate map for the copied columns. Its indices add no rational width.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.DisplayIP

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Pricing GeneralDeltaIP.Lattice
open scoped Classical

variable {P : Encoding} {D a : ℕ} {Ω : Type} {E : Env Ω}
  {I : Ω → Instance} {z : Ω → Value} {Q : ∀ i, Window.Query (I i) D}

private theorem labelsAct {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}
    (seed : Act E (fun _ ↦ Seed.seed true)) (hw : Act E (fun i ↦ widths (w i))) :
    Act E (fun i ↦ Reading.Path.labels (Bits.label (w i))) := by
  refine mapAct seed hw fun _ h ↦ ?_
  exact (totalCode h).vec fun _ r ht ↦ labelCode (h.pull r) ht

private theorem pairWidth {n m : Ω → ℕ} (π : ∀ i, Fin (n i) → Fin (m i))
    (small : Time E.N (fun i ↦ (z i).width)) :
    Time E.N (fun i ↦ (Value.pair (z i) (Reading.Path.labels (π i))).width) :=
  small.mono fun _ ↦ max_le le_rfl (Finset.sup_le fun _ _ ↦ Nat.zero_le _)

private theorem solveBox (solve : BasePricingAt (copied P) D D)
    (arg : Act E (fun i ↦ (I i).input)) (extra : Act E z)
    (small : Time E.N (fun i ↦ (z i).width))
    (q : Act E (fun i ↦ (Q i).input)) (hI : ∀ i, (I i).Promised D)
    (g : ∀ i, P (I i).m (I i).kernel (z i)) (ha : ∀ i, d₂ (I i).kernel ≤ a)
    (hn : ∀ i, 0 < (I i).n) (hq : ∀ i, (Q i).Valid) :
    Computes E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  let F := fun i ↦ Pivot.data (hI i)
  have hF : ∀ i, (F i).Valid D := fun i ↦ Pivot.valid (hI i)
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (hI i).1) hn
  have fp := Pivot.matrixAct (I := I) u arg.fst hI
  have n := arg.snd.snd.len
  obtain ⟨R, t, ht⟩ := Pivot.Data.tableAct (F := F) u n fp hF
  let J := fun i ↦ (F i).binary (R i) (Q i)
  have valid : ∀ i, Eligible D D a (J i) := fun i ↦
    (F i).binary_eligible (hF i) (ht i) (hI i) (ha i) (Q i)
  have msg := Pivot.Data.binaryAct (Q := Q) (R := R) (F := F) u fp hF t q
  have budget := Pivot.Data.binaryTime (F := F) (R := R) (Q := Q)
    (indexBound arg.fst.len) (indexBound n) hF ht hq
  let w := fun i ↦ width (Q i).lower (Q i).upper
  let π := fun i ↦ Bits.label (w i)
  have lab := labelsAct (w := w) u q.snd.snd.snd.snd.snd
  have display : ∀ i, copied P (J i).n (Cap.rowSpace (J i).sys.T)
      (.pair (z i) (Reading.Path.labels (π i))) := by
    intro i
    have onto := Bits.label_surjective (w i)
    exact ⟨_,π i,_,z i,onto,(Replication.presents onto (hF i).presentation).2,g i,rfl⟩
  obtain ⟨_,rv,hv⟩ := solve.call (J := fun i ↦ compress (J i)) u
    (compressAct (J := J) msg) (extra.pair lab) (fun i ↦ (valid i).compress)
    display (compressTime (J := J) budget) (pairWidth (E := E) π small)
  obtain ⟨_,hout,ok⟩ := Pivot.Data.restoreAct (F := F) (R := R) (Q := Q)
    u fp hF ht q hq valid rv hv
  choose x enc best using ok
  have src := n.pair ((actCongr hout enc).pair q.snd.fst)
  have sol := mapAct u src fun _ input ↦
    Window.Query.recoverCode (Q := Q) (a := x) input.fst input.snd.fst input.snd.snd
  exact ⟨_,sol,fun i ↦ ⟨_,rfl,(hq i).correct (best i)⟩⟩

theorem execute (pos : 0 < D) (solve : BasePricingAt (copied P) D D)
    (arg : Act E (fun i ↦ (I i).input)) (extra : Act E z)
    (small : Time E.N (fun i ↦ (z i).width))
    (hI : ∀ i, (I i).Promised D) (g : ∀ i, P (I i).m (I i).kernel (z i))
    (ha : ∀ i, d₂ (I i).kernel ≤ a) :
    Computes E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  obtain ⟨x,hx,hp⟩ := Window.compute (I := I) pos arg hI
  choose y eq cont done using fun i ↦ Window.splitReply (hp i)
  have out := actCongr hx eq
  let C := fun i ↦ Window.hasBox (x i)
  refine branchAct (C := C) out.fst ?_ ?_
  · choose Q enc valid hn using fun i : {i // C i} ↦ cont i.val i.property
    exact solveBox (Q := Q) solve (actOn arg C) (actOn extra C) (small.pull Subtype.val)
      (actCongr (actOn out.snd C) enc) (fun i ↦ hI i.val) (fun i ↦ g i.val)
      (fun i ↦ ha i.val) hn valid
  exact ⟨_,actOn out.snd (fun i ↦ ¬ C i),fun i ↦ done i.val i.property⟩

end GroupOptimization.GeneralDeltaIP.Gain.DisplayIP
