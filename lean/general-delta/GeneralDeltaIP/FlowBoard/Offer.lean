import GeneralDeltaIP.FlowBoard.Flags

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Board

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}


variable {Ω : Type} {F : Env Ω} {e : Fin g ≃ G} {K : Ω → Instance G}
    {y z : ∀ i, (K i).Word} {A : ∀ i, Atlas (K i).n G} {t b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (K i).n))}
    {W : ∀ i, (K i).Trial} {τ : Ω → ℚ} {d : ∀ i, (K i).Word}

omit [AddCommGroup G] in
theorem frontCode (data : SP F (fun i ↦ (K i).input e))
    (x : SP F (fun i ↦ (Atlas.number (K i).n).bits (X i)))
    (w : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ (K i).keys ((K i).front (X i) (y i))) := by
  have p := pastCode data x
  refine w.len.vec fun E l j ↦ ?_
  let P := Steps fun i ↦ (K i).s
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  have old := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have vec := Limit.contribCode (K := fun i : P ↦ K i.1) (j := fun i ↦ i.2)
    (x := fun i ↦ y i.1 i.2) (data.pull l) j k
  have left := vec.len.any (R := fun (i : P) v ↦
      v ∈ past (X i.1) ∧ (K i.1).contrib i.2 (y i.1 i.2) v ≠ 0)
    fun D h v ↦ (((p.pull (h.trans l)).mem (i := fun i ↦ i.2) v).conj
      (((vec.pull h).entry v).eqQ (Run.zeroQ D)).neg).iff fun _ ↦ by simp
  have right := vec.len.any (R := fun (i : P) v ↦
      v ∉ past (X i.1) ∧ (K i.1).contrib i.2 (y i.1 i.2) v ≠ 0)
    fun D h v ↦ (((p.pull (h.trans l)).mem (i := fun i ↦ i.2) v).neg.conj
      (((vec.pull h).entry v).eqQ (Run.zeroQ D)).neg).iff fun _ ↦ by simp
  have test : SP E (fun i : P ↦ .bit (decide ((K i.1).straddles (X i.1) i.2 (y i.1 i.2)))) :=
    (left.conj right).iff fun _ ↦ Iff.rfl
  exact (test.ite k old).congr fun _ ↦ by unfold front; split <;> rfl

omit [AddCommGroup G] in
theorem costCode (data : SP F (fun i ↦ (K i).input e))
    (w : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .rat (cost (K i).T (y i))) := by
  simp only [cost,Int.cast_sum]
  refine w.len.sumQ fun _ l j ↦ ?_
  have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  exact (row.get (i := fun i ↦ y i.1 i.2) k).snd.snd

omit [AddCommGroup G] in
theorem overlayCode (data : SP F (fun i ↦ (K i).input e))
    (p : SP F (fun i ↦ (K i).keys (y i))) (w : SP F (fun i ↦ (K i).keys (z i))) :
    SP F (fun i ↦ (K i).keys ((K i).overlay (y i) (z i))) := by
  refine w.len.vec fun _ l j ↦ ?_
  have k := (w.pull l).get (i := fun i ↦ i.2) j
  have v := (p.pull l).get (i := fun i ↦ i.2) j
  have old := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
  exact ((v.eqFin old).ite k v).congr fun _ ↦ by unfold overlay; split <;> rfl

omit [AddCommGroup G] in
theorem offerCode {yes : Ω → Prop} (data : SP F (fun i ↦ (K i).input e))
    (arg : SP F (fun i ↦ input e (W i)))
    (out : SP F (fun i ↦ output (K i).T (yes i) (z i))) :
    SP F (fun i ↦ (Offer.mk (yes i) (W i) (z i)).data e) := by
  have left := frontCode data arg.fst.fst arg.snd.fst
  have right := frontCode data arg.fst.snd arg.snd.fst
  have x := arg.fst.fst.both (left.both arg.snd.snd.fst)
  have y := arg.fst.snd.both (right.both arg.snd.snd.snd)
  have lab := overlayCode (z := z) data (tokenCode data arg) out.snd
  have a := costCode data lab
  have b := costCode (y := fun i ↦ (K i).x) data data.snd.fst
  exact (out.fst.both (x.both (y.both ((a.subQ b).both lab)))).congr fun _ ↦ by
    simp only [Offer.data,Offer.fee,Trial.label,Int.cast_sub]; rfl

omit [AddCommGroup G] in
theorem simpleBits {n : Ω → ℕ} (all : Bool) (count : SP F (fun i ↦ .idx (n i))) :
    SP F (fun i ↦ (Atlas.number (n i)).bits (if all then univ else ∅)) := by
  have num : SP F (fun i ↦ .idx (Atlas.number (n i)).n) := count.mul (Run.const F 2)
  refine num.vec fun E _ _ ↦ ?_
  cases all
  · exact (Run.no E).congr fun _ ↦ by simp
  exact (Run.yes E).congr fun _ ↦ by simp

theorem startCode (data : SP F (fun i ↦ (K i).input e)) :
    SP F (fun i ↦ (K i).nodeData e (K i).startNode) :=
  (simpleBits true data.snd.snd.fst.fst.snd.len).both
    (data.snd.fst.both (Run.const F (e.symm 0).val))

theorem stopCode (hs : ∀ i, F.oracle i = silent) (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (d i))) :
    ISP F (fun i ↦ (K i).nodeData e ((K i).stopNode (d i))) := by
  have lab : SP F (fun i ↦ .labels e (fun j ↦ ((K i).T j).h (d i j))) := by
    refine key.len.vec fun _ l j ↦ ?_
    have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have a := (key.pull l).get (i := fun i ↦ i.2) j
    exact (row.get (i := fun i ↦ d i.1 i.2) a).snd.fst
  have one : SP F (fun i ↦ .integerVector (fun _ : Fin (K i).s ↦ (1 : ℤ))) :=
    key.len.vector fun E _ _ ↦ (Run.oneQ E).congr fun _ ↦ by simp
  have m : ISP F (fun i ↦ .groupIndex e (mark (K i).T (d i))) :=
    (Limit.evalCode hs lab one).congr fun _ ↦ by simp [mark]
  have bits := simpleBits false data.snd.snd.fst.fst.snd.len
  refine m.share hs fun E l x ↦ ?_
  have z := groupMap₂ e (· - ·) (data.snd.snd.snd.pull l) x
  have eq (i) : (K i).a - mark (K i).T (K i).x - (K i).net (d i) =
      (K i).a - mark (K i).T (d i) := by rw [net_eq];abel
  unfold net at eq
  exact (((bits.pull l).both ((data.snd.fst.pull l).both z)).integer (l.silent hs)).congr
    fun i ↦ by simp only [nodeData,stopNode,eq]; rfl

end Board

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
