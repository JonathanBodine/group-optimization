import GeneralDeltaIP.FlowBoard.Tests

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

omit [AddCommGroup G] in
theorem effectCode (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (y i))) :
    SP F (fun i ↦ .integerVector ((K i).effect (y i))) := by
  have old := Partition.totalCode (w := fun i ↦ (K i).x) data data.snd.fst
  have new := Partition.totalCode (w := y) data key
  refine old.len.vector fun _ l j ↦ ?_
  exact (((new.pull l).entry j).subQ ((old.pull l).entry j)).congr
    fun _ ↦ by simp [effect_eq]

theorem netCode (hs : ∀ i, F.oracle i = silent) (data : SP F (fun i ↦ (K i).input e))
    (key : SP F (fun i ↦ (K i).keys (y i))) :
    ISP F (fun i ↦ .groupIndex e ((K i).net (y i))) := by
  have label : SP F (fun i ↦ .labels e (fun j ↦ (K i).shift j (y i j))) := by
    refine key.len.vec fun _ l j ↦ ?_
    have row := (data.fst.snd.pull l).get (i := fun i ↦ i.2) j
    have a := (key.pull l).get (i := fun i ↦ i.2) j
    have b := (data.snd.fst.pull l).get (i := fun i ↦ i.2) j
    exact groupMap₂ e (· - ·) (row.get (i := fun i ↦ y i.1 i.2) a).snd.fst
      (row.get (i := fun i ↦ (K i.1).x i.2) b).snd.fst
  have one : SP F (fun i ↦ .integerVector (fun _ : Fin (K i).s ↦ (1 : ℤ))) :=
    key.len.vector fun E _ _ ↦ (Run.oneQ E).congr fun _ ↦ by simp
  exact (Limit.evalCode hs label one).congr fun _ ↦ by simp [net]

end Board

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
