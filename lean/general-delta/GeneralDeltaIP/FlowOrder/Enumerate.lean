import GeneralDeltaIP.FlowOrder.Menu
import GeneralDeltaIP.FlowOrder.Distance

/-! # Boolean combination tables in the integer program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open GroupConstrainedIP Certificates Graphic.Grid

namespace Menu
variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {X Y : ∀ i, Menu (n i)}
    {d : ∀ i, Space (n i)}

theorem appendCode (hx : SP E (fun i ↦ (X i).code)) (hy : SP E (fun i ↦ (Y i).code)) :
    SP E (fun i ↦ ((X i).append (Y i)).code) := by
  refine (hx.appendArray hy).congr fun u ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases with
  | left l => simp [append]
  | right r => simp [append]

theorem gridCode {f : ∀ i, Fin (k i) → Fin (k i) → Finset (Fin (n i))}
    (len : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ .vec (k i) fun j ↦ .vec (k i) fun l ↦ .mask (f i j l))) :
    SP E (fun i ↦ (grid (k i) (f i)).code) :=
  data.gridBlock len

theorem nextCode (hx : SP E (fun i ↦ (X i).code)) :
    SP E (fun i ↦ (X i).next.code) := by
  refine appendCode (gridCode hx.len ?_)
    (appendCode (gridCode hx.len ?_) (gridCode hx.len ?_))
  all_goals
    refine hx.len.vec fun _ l j ↦ (hx.len.pull l).vec fun _ r v ↦ ?_
    have a := ((hx.pull l).get (i := fun i ↦ i.2) j).pull r
    have b := (hx.pull (r.trans l)).get (i := fun i ↦ i.2) v
    refine a.len.mask fun _ t k ↦ ?_
    have p := (a.pull t).mem k
    have q := (b.pull t).mem k
  · exact (p.disj q).iff fun _ ↦ mem_union.symm
  · exact (p.conj q).iff fun _ ↦ mem_inter.symm
  exact (p.conj q.neg).iff fun _ ↦ mem_sdiff.symm

def distances {n : ℕ} (d : Space n) : Value :=
  .vec n fun i ↦ .rats fun j ↦ d.dist i j

theorem entry {x y : ∀ i, Fin (n i)}
    (data : SP E (fun i ↦ distances (d i)))
    (hx : SP E (fun i ↦ .idx (x i).val)) (hy : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat ((d i).dist (x i) (y i))) :=
  (data.get hx).entry hy

theorem dir {x y : ∀ i, Fin (n i)} (b : Bool)
    (data : SP E (fun i ↦ distances (d i)))
    (hx : SP E (fun i ↦ .idx (x i).val)) (hy : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .rat (if b then (d i).dist (x i) (y i) else (d i).dist (y i) (x i))) := by
  cases b
  · exact entry data hy hx
  exact entry data hx hy

theorem diskCode (b : Bool) (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (disks (d i) b).code) := by
  refine gridCode data.len (data.len.vec fun _ l x ↦ (data.len.pull l).vec fun _ r y ↦ ?_)
  have radius := dir b (data.pull (r.trans l)) (x.pull r) y
  refine (data.len.pull (r.trans l)).mask fun _ t z ↦ ?_
  have dist := dir b (data.pull (t.trans (r.trans l))) (x.pull (t.trans r)) z
  exact (dist.leQ (radius.pull t)).iff fun _ ↦ by simp [ball]

theorem baseCode (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (base (d i)).code) := by
  refine appendCode ?_ (appendCode ?_ (appendCode ?_
    (appendCode (diskCode false data) (diskCode true data))))
  · exact (Run.one E).vec fun _ l _ ↦ (data.len.pull l).mask fun D _ _ ↦
      ((Run.oneQ D).eqQ (Run.zeroQ D)).congr fun _ ↦ by simp [one]
  · exact (Run.one E).vec fun _ l _ ↦ (data.len.pull l).mask fun D _ _ ↦
      ((Run.oneQ D).eqQ (Run.oneQ D)).congr fun _ ↦ by simp [one]
  refine data.len.vec fun _ l x ↦ (data.len.pull l).mask fun _ r y ↦ ?_
  exact (y.lt (x.pull r)).iff fun _ ↦ by simp [below]

theorem formulasCode (l : ℕ) (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ (formulas (d i) l).code) := by
  induction l with
  | zero => exact baseCode data
  | succ l ih => exact nextCode ih

theorem nearCode (data : SP E (fun i ↦ distances (d i))) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .mask (near (d i) j)) := by
  refine data.len.vec fun _ l x ↦ (data.len.pull l).mask fun F r y ↦ ?_
  have a := entry (data.pull (r.trans l)) (x.pull r) y
  have b := entry (data.pull (r.trans l)) y (x.pull r)
  have ok {q : Steps (fun i : Steps n ↦ n i.1) → ℚ} (h : SP F (fun i ↦ .rat (q i))) :
      SP F (fun i ↦ .bit (decide (q i ≤ 1/4))) := by
    have t := h.addQ h
    exact ((t.addQ t).leQ (Run.oneQ F)).iff fun _ ↦ by constructor <;> intro <;> linarith
  exact ((ok a).conj (ok b)).iff fun _ ↦ by simp [near]

end Menu
end GroupOptimization.GeneralDeltaIP.Flow.Orders
