import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinValues

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

universe v
variable {Ω : Type v} {E : Env Ω} {k r m : Ω → ℕ}
    {M : ∀ i, Mat ℤ (r i) (k i)} {W : ∀ i, Fractions (k i)} {T : Ω → Fractions 1}
    {d h : ∀ i, Vec ℤ (r i)} {f j : Ω → Option ℤ} {s : LPSolver}

theorem attachProgram {x : ∀ i, Vec ℤ (k i)} {t : Ω → ℤ}
    (hx : SP E (fun i ↦ .integerVector (x i))) (ht : SP E (fun i ↦ .rat (t i))) :
    SP E (fun i ↦ .integerVector (attach (x i) (t i))) := by
  have b : SP E (fun i ↦ .integerVector (fun _ : Fin 1 ↦ t i)) :=
    (Run.one E).vector fun _ l _ ↦ ht.pull l
  exact (appendProgram hx b).congr fun _ ↦ by rw [append_one]

theorem stripsProgram (ha : SP E (fun i ↦ .integerMatrix (M i)))
    (hd : SP E (fun i ↦ .integerVector (d i))) :
    SP E (fun i ↦ .integerMatrix (strips (M i) (d i))) :=
  hd.len.vec fun _ l hi ↦ attachProgram (x := fun i : Steps r ↦ M i.1 i.2) (t := fun i : Steps r ↦ d i.1 i.2)
    ((ha.pull l).get (i := fun i ↦ i.2) hi) ((hd.pull l).entry hi)

theorem edgeProgram {s : ℤ} (hn : SP E (fun i ↦ .idx (k i)))
    (hf : SP E (fun i ↦ .endpoint (f i))) (hs : SP E (fun _ ↦ .rat s)) :
    SP E (fun i ↦ .integerMatrix (edge (k i) (f i) s)) := by
  have a : SP E (fun i ↦ .rat ((if (f i).isSome then s else 0 : ℤ) : ℚ)) :=
    (hf.fst.holds.ite hs (Run.zeroQ E)).congr fun i ↦ by simp [apply_ite Value.rat]
  have row := attachProgram (zeroProgram hn) a
  exact (Run.one E).vec fun _ l _ ↦ row.pull l

theorem systemProgram (ha : SP E (fun i ↦ .integerMatrix (M i)))
    (hn : SP E (fun i ↦ .idx (k i))) (hd : SP E (fun i ↦ .integerVector (d i)))
    (hf : SP E (fun i ↦ .endpoint (f i))) (hj : SP E (fun i ↦ .endpoint (j i))) :
    SP E (fun i ↦ .integerMatrix (system (M i) (d i) (f i) (j i))) :=
  stackProgram (stripsProgram ha hd)
    (stackProgram (edgeProgram hn hf ((Run.oneQ E).negQ.congr fun _ ↦ by simp))
      (edgeProgram hn hj ((Run.oneQ E).congr fun _ ↦ by simp)))

theorem rhsProgram (hb : SP E (fun i ↦ .integerVector (h i)))
    (hf : SP E (fun i ↦ .endpoint (f i))) (hj : SP E (fun i ↦ .endpoint (j i))) :
    SP E (fun i ↦ .integerVector (rhs (h i) (f i) (j i))) := by
  refine appendProgram hb (appendProgram ?_ ?_)
  · refine (Run.one E).vector fun _ l _ ↦ ?_
    exact (hf.snd.negQ.pull l).congr fun _ ↦ by simp
  exact (Run.one E).vector fun _ l _ ↦ hj.snd.pull l

theorem plugProgram (hc : SP E (fun i ↦ .fractions (W i))) (ht : SP E (fun i ↦ .fractions (T i))) :
    SP E (fun i ↦ .fractions (plug (W i) (T i))) := by
  have a := appendProgram (b := fun i ↦ (W i).num) (d := fun i ↦ (T i).num) hc.fst ht.fst
  have e := Run.concat (U := fun _ ↦ ℕ) (encode := fun _ t ↦ .rat t)
    (x := fun i ↦ (W i).den) (y := fun i ↦ (T i).den) hc.snd ht.snd
  exact (a.both e).congr fun _ ↦ by simp only [append_one];rfl

end GroupOptimization.GroupConstrainedIP.Localization
