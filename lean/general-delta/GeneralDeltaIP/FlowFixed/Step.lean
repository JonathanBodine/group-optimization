import GeneralDeltaIP.FlowFixed.DP
import GroupOptimization.Minimization.Masks

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {g : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {E : Env Ω} {s n k : Ω → ℕ} {T : ∀ i, Fin (s i) → Menu G}
  {M : ∀ i, Limits (T i)} {x y : ∀ i, Bid (T i)}
  {j : ∀ i, Fin (s i)} {U : ∀ i, G → Bid (T i)}

section
omit [AddCommGroup G]

theorem priceCode (menu : SP E (fun i ↦ menus (T i) e))
    (arg : SP E (fun i ↦ .idx (k i))) (bid : SP E (fun i ↦ (x i).data)) :
    SP E (fun i ↦ .rat (price (T i) (k i) (x i).x)) := by
  simp only [price,past,sum_filter,Int.cast_sum,Int.cast_ite,Int.cast_zero]
  refine menu.len.sumQ fun D l row ↦ ?_
  have left := (menu.pull l).get (i := fun i ↦ i.2) row
  have key := (bid.snd.pull l).get (i := fun i ↦ i.2) row
  have val := (left.get (i := fun i ↦ (x i.1).x i.2) key).snd.snd
  exact (row.lt (arg.pull l)).iteQ val (Run.zeroQ D)

theorem beatsCode (menu : SP E (fun i ↦ menus (T i) e))
    (arg : SP E (fun i ↦ .idx (k i))) (l : SP E (fun i ↦ (x i).data))
    (r : SP E (fun i ↦ (y i).data)) :
    SP E (fun i ↦ .bit (decide (beats (k i) (x i) (y i)))) := by
  have le := (priceCode menu arg l).leQ (priceCode menu arg r)
  exact (r.fst.imp (l.fst.conj le)).iff fun _ ↦ by simp only [beats,Int.cast_le]

theorem winnerCode {v : ∀ i, Fin (n i) → Bid (T i)}
    (menu : SP E (fun i ↦ menus (T i) e)) (arg : SP E (fun i ↦ .idx (k i)))
    (bids : SP E (fun i ↦ .vec (n i) fun j ↦ (v i j).data)) (pos : ∀ i, 0 < n i) :
    SP E (fun i ↦ (v i (pick (winner (k i) (v i) (pos i)))).data) := by
  have idx := bids.len.selectIndex (R := fun i j ↦ ∀ l, beats (k i) (v i j) (v i l))
    (fun i ↦ winner (k i) (v i) (pos i)) ?_
  · exact bids.get idx
  intro _ h j
  have entry := (bids.pull h).get (i := fun i ↦ i.2) j
  refine (bids.len.pull h).all (R := fun i l ↦ beats (k i.1) (v i.1 i.2) (v i.1 l))
    fun _ r l ↦ ?_
  exact beatsCode (menu.pull (r.trans h)) (arg.pull (r.trans h)) (entry.pull r)
    ((bids.pull (r.trans h)).get (i := fun i ↦ i.2) l)

end

def state {s : ℕ} {T : Fin s → Menu G} (e : Fin g ≃ G) (U : G → Bid T) :=
  Value.vec g fun i ↦ (U (e i)).data

omit [AddCommGroup G] in
theorem lookup {a : Ω → G} (data : SP E (fun i ↦ state e (U i)))
    (key : SP E (fun i ↦ .groupIndex e (a i))) :
    SP E (fun i ↦ (U i (a i)).data) :=
  (data.get (i := fun i ↦ e.symm (a i)) key).congr fun i ↦ by simp

theorem advanceCode (ne : ∀ i j, 0 < (T i j).size)
    (menu : SP E (fun i ↦ menus (T i) e)) (mask : SP E (fun i ↦ masks (T i) (M i)))
    (arg : SP E (fun i ↦ .idx (j i).val)) (bids : SP E (fun i ↦ state e (U i))) :
    SP E (fun i ↦ state e (advance (M i) (ne i) (U i) (j i))) := by
  refine Run.fixedVector fun a ↦ ?_
  have row := menu.get (i := j) arg
  have yes := mask.get (i := j) arg
  let v (i : Ω) := branch (M i) (U i) (j i) (e a)
  refine winnerCode (v := v) menu (arg.add (Run.const E 1)) ?_ (fun i ↦ ne i (j i))
  refine row.len.vec fun D l t ↦ ?_
  have skip := (row.pull l).get (i := fun i ↦ i.2) t
  have key := groupMap e e (fun b ↦ e a - b) skip.snd.fst
  have old := lookup (bids.pull l) key
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact ((yes.pull l).mem (i := fun i ↦ i.2) t |>.conj old.fst).iff fun _ ↦ Iff.rfl
  refine old.snd.len.vec fun F h col ↦ ?_
  have prev := (old.snd.pull h).get (i := fun i ↦ i.2) col
  refine ((col.eqFin (arg.pull (h.trans l))).ite (t.pull h) prev).congr fun i ↦ ?_
  dsimp [v,branch]
  split
  · next he =>
      obtain ⟨i,c⟩ := i
      dsimp only at he ⊢
      subst c
      rw [Function.update_self]
  next he => rw [Function.update_of_ne he]

end Marks

end GroupOptimization.GeneralDeltaIP.Flow.Tables
