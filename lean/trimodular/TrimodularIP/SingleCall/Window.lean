import TrimodularIP.SingleCall.Active
import TrimodularIP.SingleCall.Branch

/-! # Proposition 2.3. Full-column-rank reduction with one optional query. -/

noncomputable section
namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Program Short Short.Translation Short.Basis
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}

theorem positive
    (arg : Act E (fun i ↦ (I i).input))
    (hn : ∀ i, 0 < (I i).n)
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n)
    (h : ∀ i, RankMinors (I i).A 3) :
    Once E (fun i ↦ 7 * (I i).m * (I i).n) (fun i ↦ acceptable (I i)) := by
  have u := seedOfFractions (w := fun i ↦ (I i).c) arg.snd.snd hn
  obtain ⟨o,ho,hp⟩ := inputAct u arg hr h
  choose U x eq hu ok using hp
  have data := actCongr ho eq
  have hx := data.snd.snd.snd
  choose y z he using fun i ↦ hasStatus (ok i)
  let C := fun i ↦ status (x i) = 0
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    mapAct u (actCongr hx he) fun D h ↦ h.fst.fst.eq (Run.zero D)
  refine Once.branch test ?_ ?_
  · have us := actOn u C
    have out : Act (E.on C) (fun _ ↦ noResult) :=
      mapAct us us fun D _ ↦ (Run.no D).both (.no D)
    refine Once.pure (actOn arg.snd.snd.fst.len C) ?_
    exact ⟨_,out,fun i ↦ ⟨.infeasible,rfl,
      lift_empty (I := I i.1) (hu i.1).unit (stopped (ok i.1) i.2)⟩⟩
  let N := fun i ↦ ¬ C i
  exact activeCall (I := fun i : {i // N i} ↦ I i.val) (U := fun i ↦ U i.val)
    (actOn u N) (actOn data.fst N) (actOn data.snd.fst N)
    (actOn arg.snd.fst N) (actOn data.snd.snd.fst N) (actOn hx N)
    (fun i ↦ Nat.succ_le_of_lt (hn i.val)) (fun i ↦ hu i.val) (fun i ↦ ok i.val) (fun i ↦ i.2)

/-- Compute the optional request before receiving any answer. The zero-variable
case and infeasible relaxation use no query. -/
theorem full (arg : Act E (fun i ↦ (I i).input))
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n)
    (h : ∀ i, RankMinors (I i).A 3) :
    Once E (fun i ↦ 7 * (I i).m * (I i).n) (fun i ↦ acceptable (I i)) := by
  let C := fun i ↦ (I i).n = 0
  refine Once.branch (C := C) arg.snd.snd.fst.len.empty ?_ ?_
  · exact Once.pure (actOn arg.snd.snd.fst.len C)
      (emptyAct (I := fun i : {i // C i} ↦ I i.val) (actOn arg C) (fun i ↦ i.2))
  exact positive (I := fun i : {i // ¬ C i} ↦ I i.val)
    (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.2)
    (fun i ↦ hr i.val) (fun i ↦ h i.val)

end GroupOptimization.TrimodularIP.SingleCall
