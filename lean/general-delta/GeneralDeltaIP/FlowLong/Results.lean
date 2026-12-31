import GeneralDeltaIP.FlowLong.Scale
import GeneralDeltaIP.FlowLong.Guess

/-! # Solving a positive gap by cut decomposition and ordered quotient lifts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Long

open Finset GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
    {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Fin g ≃ G} {K : Ω → Instance G}

theorem large [Fintype G] (repair : CheapRepair) (atlas : AtlasPrice) (order : OrderPrice)
    (smaller : ∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (K i).input e)) (ok : ∀ i, (K i).Ready r) :
    Hits src K (fun i z ↦ (K i).optimal z ∧ 2 * (K i).q.R ≤ (K i).excess z) := by
  let m := fun i ↦ count (K i)
  have times := Binary.map seed data fun _ a ↦ timeCode a
  have len : Binary src (fun i ↦ .idx (m i)) := Binary.map seed times fun _ a ↦ a.len
  let arg := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have ss := arg.fst.seq (seed.pull Sigma.fst)
  have dd := arg.fst.seq (data.pull Sigma.fst)
  have ts := arg.fst.seq (times.pull Sigma.fst)
  have tick := Binary.map ss (ts.pair arg.snd) fun _ h ↦ h.fst.entry (j := fun i ↦ i.2) h.snd
  have call := fixed (K := fun i : Steps m ↦ K i.1) (t := fun i ↦ time (K i.1) i.2)
    repair atlas order smaller ss dd tick (fun i ↦ ok i.1) (fun _ ↦ time_pos _ _)
  refine (collect seed data len (fun i j ↦ target (K i) (time (K i) j)) call).mono ?_
  rintro i z ⟨opt,big⟩
  obtain ⟨j,a,b⟩ := guesses (ok i) opt big
  exact ⟨j,opt,big,a,b⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Long

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Long

theorem fromOrder : FromOrder := by
  intro cut repair atlas order r G _ _ g e lower smaller Ω src K hs hd ok
  have seed := bitData_iff.mp hs
  have data := bitData_iff.mp hd
  obtain ⟨yes,y,h,spec⟩ := cut r e lower (J := K) hs hd ok
  have short : Hits src K (fun i z ↦ (K i).optimal z ∧ (K i).excess z < 2 * (K i).q.R) :=
    ⟨fun i ↦ ⟨yes i,y i⟩,bitData_iff.mp h,fun i ↦ ⟨(spec i).1,
      fun z p ↦ (spec i).2 z p.1 p.2⟩⟩
  have long := large repair atlas order smaller seed data ok
  refine Long.finish ((short.merge long seed data).mono ?_)
  intro i z opt
  exact (lt_or_ge ((K i).excess z) (2 * (K i).q.R)).imp (And.intro opt) (And.intro opt)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
