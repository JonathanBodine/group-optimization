import TrimodularIP.RecoveryCode.FixCode
import TrimodularIP.RecoveryCode.Storage

/-! # Recovering a fully fixed box -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem stageCode {q : Tester} (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (ht : Binary src (fun i ↦ .rat (t i))) (hT : Binary src (fun i ↦ token (m i) (T i))) :
    Binary src (fun i ↦ (stage q (X i) (w i) (t i) (T i) (m i)).encoded (w i)) := by
  let Y := fun i ↦ stage q (X i) (w i) (t i) (T i)
  have hm : Binary src (fun i ↦ .idx (m i)) := Act.len arg.fst
  refine Binary.loop (v := fun i j ↦ (Y i j).encoded (w i)) hm arg ?_ ?_
  · have s := arg.sized.pull (Sigma.fst : Steps m → Ω)
    exact (s.add ((Small.const 2).mul (s.add (.const 4)))).mono fun i ↦
      signed_size (signed_stage q _ _ _ _ _) _
  let π := Sigma.fst (β := fun i ↦ Fin (m i))
  have d := Binary.arg (fun i : Steps m ↦ src i.1)
    (fun i ↦ .pair (.idx i.2.val) ((Y i.1 i.2.val).encoded (w i.1)))
  have v (i : Steps m) : (Y i.1 i.2.val).Admissible :=
    (stage_correct test (hx i.1) _ i.2.isLt.le).1.valid
  have r := fixNextCode (j := fun i : Steps m ↦ i.2) (T := fun i ↦ T i.1) (t := fun i ↦ t i.1)
    (w := fun i ↦ w i.1) test v (fun i ↦ hl i.1)
    (d.fst.seq (seed.pull π)) d.snd.snd (d.fst.seq (ht.pull π)) (d.fst.seq (hT.pull π)) d.snd.fst
  exact r.congr fun i ↦ by simp only [Y,stage_step i.2]

end GroupOptimization.TrimodularIP.UnitBox.Recovery
