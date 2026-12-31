import GeneralDeltaIP.FlowTariff.Axis

/-! # Computing the comparison and orientation coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

variable {j k : ∀ i, Fin (m i)} {b : Ω → Bool}

theorem slopeCode (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (slope (j i) (k i) (b i))) := by
  have yes := boolCode r
  have one := Run.oneQ E
  refine ((p.eqFin q).ite (yes.ite one.negQ (Run.zeroQ E)) (yes.ite one one.negQ)).congr
    fun i ↦ ?_
  by_cases h : j i = k i <;> cases b i <;> simp [slope,sgn,h]

theorem factorCode (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (factor (j i) (k i) (b i))) := by
  have one := Run.oneQ E
  refine (((p.eqFin q).conj (boolCode r).neg).ite one one.negQ).congr fun i ↦ ?_
  by_cases h : j i = k i <;> cases b i <;> simp [factor,h]

theorem capCode (trial : Bool) (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ .rat (cap trial (b i))) := by
  have one := Run.oneQ E
  cases trial
  · refine ((boolCode r).ite one one.negQ).congr fun i ↦ ?_
    cases b i <;> simp [cap]
  exact one.congr fun _ ↦ by simp [cap]

theorem pairCode {v w : ∀ i, Fin (m i)} (p : SP E (fun i ↦ .idx (j i).val))
    (q : SP E (fun i ↦ .idx (k i).val)) (r : SP E (fun i ↦ .idx (v i).val))
    (s : SP E (fun i ↦ .idx (w i).val)) :
    SP E (fun i ↦ .rat (u (j i,k i) (v i,w i))) := by
  refine (((p.eqFin r).conj (q.eqFin s)).ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ ?_
  simp [u,apply_ite Value.rat]

theorem bandRow (trial : Bool) (a : SP E (fun i ↦ graphCode (f i)))
    (p : SP E (fun i ↦ .idx (j i).val)) (q : SP E (fun i ↦ .idx (k i).val))
    (r : SP E (fun i ↦ Numbering.binary.key (b i))) :
    SP E (fun i ↦ (cN (n i) (m i)).table fun t ↦
      .rat (entry (f i) trial (.inr (.inr (j i,k i,b i))) t)) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  refine colsCode (fun i t ↦ .rat (entry (f i) trial (.inr (.inr (j i,k i,b i))) t))
    hn hm ((Run.zeroQ E).congr fun _ ↦ by simp [entry])
    (hn.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entry]) ?_ ?_
  · have dir : SP E (fun i ↦ .integerVector (f i (k i)).val) := a.snd.get q
    refine hm.vec fun _ l x ↦ (hn.pull l).vec fun _ t v ↦ ?_
    have unit := Relax.CoreCode.unitCode (p.pull l) x
    have prod := ((slopeCode p q r).pull l).mulQ unit
    refine ((prod.pull t).mulQ (axisCode ((dir.pull l).pull t) v)).congr fun i ↦ ?_
    simp only [entry,Int.cast_mul]
    rfl
  refine hm.vec fun _ l x ↦ (hm.pull l).vec fun _ t y ↦ ?_
  have unit := pairCode ((p.pull l).pull t) ((q.pull l).pull t) (x.pull t) y
  exact ((((factorCode p q r).pull l).pull t).mulQ unit).congr fun _ ↦ by simp [entry]

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
