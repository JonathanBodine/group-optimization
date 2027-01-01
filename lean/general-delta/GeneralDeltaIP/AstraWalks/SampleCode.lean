import GeneralDeltaIP.AstraWalks.Sample

/-! # Computing the repeated list, including the width bound on all stored weights -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Lottery

open Finset GainGraphs GroupSFM GroupSFM.Machine GroupConstrainedIP Paper.S6.Tolls NetworkOpt
open scoped Classical

variable {g c : ℕ}

def data (L : Lottery g c) : Value :=
  .pair (.pricedGraph L.J.g L.J.D) (cyclesInput L.U)

theorem width (L : Lottery g c) (t : ℕ) : (Value.rats (L.state t)).width ≤ t+3 := by
  refine Value.rats_width fun i ↦ ?_
  have eq : L.state t i = ((2 ^ L.count t i : ℕ) : ℚ) := by simp [state,weights]
  rw [eq]
  simp only [RationalTape.ratSize,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,Nat.size_pow]
  have one : Nat.size 1 = 1 := by decide
  have le := L.count_le t i
  omega

variable {Ω : Type*} {E : Env Ω} {L : Ω → Lottery g c} {t : Ω → ℕ}

theorem vertices (h : SP E (fun i ↦ (L i).data)) {r : ∀ i, Fin (L i).U.count}
    (hr : SP E (fun i ↦ .idx (r i).val)) :
    SP E (fun i ↦ .mask ((L i).U.C (r i)).verts) := by
  have arcs : SP E (fun i ↦ .pathIds ((L i).U.C (r i)).arcs) := h.snd.fst.get (i := r) hr
  have ht := arcs.pathMap (f := fun i ↦ (L i).J.D.D.tail) h.fst.snd.fst.fst
  refine h.fst.fst.mask fun _ l i ↦ ?_
  exact ((ht.pull l).pathMem i).iff fun _ ↦ by simp [SimpleCycle.verts]

theorem selection (h : SP E (fun i ↦ (L i).data))
    (u : SP E (fun i ↦ .rats ((L i).state (t i)))) :
    SP E (fun i ↦ .idx ((L i).draw ((L i).count (t i))).val) := by
  refine h.snd.fst.len.selectIndex (fun i ↦ (L i).feasible ((L i).count (t i))) ?_
  intro F l j
  have m := vertices (h.pull l) (r := fun i ↦ i.2) j
  have sum : SP F (fun i ↦ .rat (∑ v ∈ ((L i.1).U.C i.2).verts, (L i.1).state (t i.1) v)) := by
    refine (m.len.sumQ (x := fun (i : Steps (fun u ↦ (L u).U.count)) (v : Fin (L i.1).J.n) ↦ if v ∈ ((L i.1).U.C i.2).verts then
      (L i.1).state (t i.1) v else 0) ?_).congr fun _ ↦ by simp
    exact fun D r i ↦ ((m.pull r).mem i).iteQ ((u.pull (r.trans l)).entry i) (Run.zeroQ D)
  exact ((((Run.const F (cycleBudget g c)).castQ).mulQ sum).leQ (u.pull l).sumQArray).iff fun _ ↦ Iff.rfl

theorem advance (h : SP E (fun i ↦ (L i).data))
    (u : SP E (fun i ↦ .rats ((L i).state (t i)))) :
    SP E (fun i ↦ .rats ((L i).state (t i + 1))) := by
  have m := vertices h (r := fun i ↦ (L i).draw ((L i).count (t i))) (selection h u)
  refine u.len.vector fun _ l j ↦ ?_
  have p := (u.pull l).entry (j := fun i ↦ i.2) j
  exact (((m.pull l).mem j).iteQ (p.addQ p) p).congr fun i ↦ by rw [step]; rfl

theorem init (h : SP E (fun i ↦ (L i).data)) :
    SP E (fun i ↦ .rats ((L i).state 0)) := by
  exact h.fst.fst.vector (x := fun i ↦ (L i).state 0) fun F _ _ ↦
    (Run.oneQ F).congr fun i ↦ by simp [state,weights,count]

theorem bound (h : SP E (fun i ↦ (L i).data)) (k : SP E (fun i ↦ .idx (t i))) :
    Storage E t (fun i j ↦ Value.rats ((L i).state j)) (fun _ _ _ ↦ True) := by
  have n : SP E (fun i ↦ .idx (L i).J.n) := h.fst.fst
  constructor
  · refine (((n.idx_time.add n.idx_time).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    exact (Value.rats_words _).le
  · refine ((k.idx_time.add (.const 3)).pull Sigma.fst).of_time.mono fun i ↦ ?_
    exact (width (L i.1) i.2.val).trans (Nat.add_le_add_right i.2.isLt.le 3)

theorem iterates (h : SP E (fun i ↦ (L i).data)) (k : SP E (fun i ↦ .idx (t i))) :
    SP E (fun i ↦ .rats ((L i).state (t i))) := by
  refine k.fold (s := fun i j ↦ Value.rats ((L i).state j)) (init h) (bound h k) ?_
  intro F l _ a
  exact advance (E := F) (L := fun i ↦ L i.1) (t := fun i ↦ i.2.val) (h.pull l) a

theorem code (h : SP E (fun i ↦ (L i).data)) :
    SP E (fun i ↦ cycleCode (L i).result) := by
  refine ((Run.const E (cycleBudget g c)).mul h.fst.fst).vec fun _ l j ↦ ?_
  have u := iterates (t := fun i ↦ i.2.val) (h.pull l) j
  have r := selection (h.pull l) u
  exact (h.snd.fst.pull l).get (i := fun i ↦ (L i.1).draw ((L i.1).count i.2.val)) r

end GroupOptimization.GeneralDeltaIP.AstraWalks.Lottery
