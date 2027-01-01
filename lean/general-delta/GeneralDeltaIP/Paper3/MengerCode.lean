import GeneralDeltaIP.Paper3.MengerPack
import GeneralDeltaIP.Paper3.MengerHallCode
import GeneralDeltaIP.ReachCode.VisitCode

/-! # Compiling marker adjacency, extraction and reachability -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
  {G : ∀ i, Table (n i)} {X Y : ∀ i, Set (Fin (n i))}
  {F : ∀ i, Table (n i + k i)} {x y : ∀ i, Fin (n i)} {z : ∀ i, Fin (k i)}

theorem sumCode {f : ∀ i, Fin (n i + k i) → Value}
    (a : SP E fun i ↦ .vec (n i) fun x ↦ f i (loc (k i) x))
    (b : SP E fun i ↦ .vec (k i) fun z ↦ f i (mark (n i) z)) :
    SP E fun i ↦ .vec (n i + k i) (f i) := by
  refine (Run.concat (U := fun _ ↦ Value) (encode := fun _ ↦ id)
    (x := fun i x ↦ f i (loc (k i) x)) (y := fun i z ↦ f i (mark (n i) z)) a b).congr
    fun i ↦ congrArg (Value.vec _) ?_
  funext j
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

theorem routeCode (count : SP E fun i ↦ .idx (k i))
    (graph : SP E fun i ↦ encode (G i))
    (first : SP E fun i ↦ .mask (X i).toFinset) (last : SP E fun i ↦ .mask (Y i).toFinset) :
    SP E fun i ↦ encode (route (G i) (X i) (Y i) (k i)) := by
  unfold encode
  refine sumCode ?_ ?_
  · refine first.len.vec fun _ l hx ↦ sumCode ?_ ?_
    · refine (first.len.pull l).vec fun _ r hy ↦ ?_
      have e := entryCode (graph.pull (r.trans l)) (hx.pull r) hy
      exact (((hx.pull r).eqFin hy).disj e).iff fun _ ↦ by
        rw [loc,loc,route_step]; rfl
    · refine (count.pull l).vec fun _ r _ ↦ ?_
      exact (((last.pull l).mem hx).pull r).iff fun _ ↦ by
        rw [Set.mem_toFinset,loc,mark,route_step]; rfl
  · refine count.vec fun _ l _ ↦ sumCode ?_ ?_
    · refine (first.len.pull l).vec fun _ r hy ↦ ?_
      exact ((first.pull (r.trans l)).mem hy).iff fun _ ↦ by
        rw [Set.mem_toFinset,loc,mark,route_step]; rfl
    · refine (count.pull l).vec fun D _ _ ↦ (Run.no D).congr fun i ↦ ?_
      apply congrArg Value.bit
      symm
      apply decide_eq_false
      rw [mark,mark,route_step]
      exact id

def arcs {n : ℕ} (R : Table n) :=
  Finset.univ.filter (fun e : Fin n × Fin n ↦ R e.1 e.2)

theorem reachCode (data : SP E fun i ↦ encode (G i))
    (s : SP E fun i ↦ .idx (x i).val) (t : SP E fun i ↦ .idx (y i).val) :
    SP E fun i ↦ .bit (decide (Relation.ReflTransGen (G i) (x i) (y i))) := by
  have edges : SP E (fun i ↦ (Stable.Numbering.fin (n i)).edges (arcs (G i))) := by
    refine data.congr fun i ↦ ?_
    simp [encode,Stable.Numbering.edges,Stable.Numbering.table,Stable.Numbering.fin,arcs]
    rfl
  have h := Stable.Numbering.canReachCode (L := fun i ↦ Stable.Numbering.fin (n i))
    (s := x) (t := y) edges s t
  exact h.iff fun _ ↦ by simp [Stable.CanReach,arcs]

theorem innerCode (size : SP E fun i ↦ .idx (n i))
    (data : SP E fun i ↦ encode (F i)) : SP E fun i ↦ encode (inner (F i)) := by
  unfold encode
  refine size.vec fun _ l hx ↦ (size.pull l).vec fun H r hy ↦ ?_
  exact entryCode (E := H) (x := fun i ↦ loc (k i.1.1) i.1.2) (y := fun i ↦ loc (k i.1.1) i.2)
    (data.pull (r.trans l)) (hx.pull r) hy

theorem basinCode (size : SP E fun i ↦ .idx (n i))
    (data : SP E fun i ↦ encode (F i)) (index : SP E fun i ↦ .idx (z i).val) :
    SP E fun i ↦ .mask (basin (F i) (z i)).toFinset := by
  have row : SP E (fun i ↦ .idx (mark (n i) (z i)).val) := size.add index
  refine size.mask fun _ l hy ↦ ?_
  refine ((size.pull l).any (R := fun (i : Steps n) x ↦
    F i.1 (mark (n i.1) (z i.1)) (loc (k i.1) x) ∧
    Relation.ReflTransGen (inner (F i.1)) x i.2) ?_).iff fun _ ↦ by rw [Set.mem_toFinset]; rfl
  intro H r hx
  have e := entryCode (E := H) (x := fun i ↦ mark (n i.1.1) (z i.1.1)) (y := fun i ↦ loc (k i.1.1) i.2)
    (data.pull (r.trans l)) (row.pull (r.trans l)) hx
  exact e.conj (reachCode ((innerCode size data).pull (r.trans l)) hx (hy.pull r))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
