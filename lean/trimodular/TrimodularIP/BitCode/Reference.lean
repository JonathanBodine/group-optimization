import TrimodularIP.BitCode.Rows
import TrimodularIP.SearchCode.ChartCode
import TrimodularIP.RecoveryCode.Start

/-!
# Lemma 3.3(a) with the original rational query as input
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



/-- Neither the prime modulus nor the modular dependence is input. -/
structure Reference (K : ℕ) where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  u : Query n
  J : Finset (Fin m)
  valid : X.Admissible
  near : ∃ p μ, X.CloseRows (liftQ u) K J p μ

namespace Reference
variable {K : ℕ} (r : Reference K)

def source := Value.pair (r.X.encoded r.w) (.pair (.rat r.t) (.pair (.rats r.u) (.mask r.J)))

def ok := answer r.X r.w r.t (liftQ r.u)

def job : Job :=
  ⟨K,r.m,r.n,r.X,r.w,r.t,liftQ r.u,Chart.slacks r.X r.u,r.J,r.near.choose,
    r.valid.full,r.valid.minors,funext (Chart.slacks_eq _ _),r.near.choose_spec⟩

theorem positive : 0 < r.n := by
  obtain ⟨a,_,_⟩ := r.job.entry
  exact (Nat.zero_le a.val).trans_lt a.isLt

theorem arg : Binary (@source K) (@source K) := Certificates.Act.arg _ rfl

theorem seed : Binary (@source K) (fun _ ↦ Seed.seed true) :=
  Recovery.seedOfBox (fun j ↦ j.valid) (fun j ↦ j.positive) arg.fst

theorem readPrime {E : Env (Reference K)} (h : SP E source) :
    SP E (fun j ↦ .idx j.job.p.natAbs) := by
  have hX : SP E (fun j ↦ .mat (overQ j.job.X.Q)) := h.fst.fst
  have hJ : SP E (fun j ↦ .mask j.job.J) := h.snd.snd.snd
  have ho : SP E (fun j ↦ .indices fun k ↦ (j.job.order k).val) :=
    hX.greedyOrder hJ (fun j ↦ j.job.rank)
  have hb : SP E (fun j ↦ .mat (overQ j.job.block)) := hX.pickRows ho
  apply Chart.indexCode _ (fun j ↦ j.job.prime)
  exact hb.determinant.absQ.congr fun j ↦ congrArg Value.rat
    (by rw [← j.job.magnitude,Int.cast_abs,Lattice.Inverse.detCast])

/-- Process the unaugmented input, determining the necessary prime
from the marked row basis and computing the slack values internally. -/
theorem prepare : Binary (@source K) (fun j ↦ j.job.src) := by
  refine Binary.map seed (seed.pair arg) fun D h ↦ ?_
  have hs := Chart.slackCode h.snd.fst h.snd.snd.snd.fst
  exact h.fst.both ((h.snd.fst.both (h.snd.snd.fst.both hs)).both
    (h.snd.snd.snd.snd.both (readPrime h.snd)))

theorem timed (K : ℕ) : Procedure (@source K) (@ok K) :=
  ((Job.fromRows K).pull (fun j : Reference K ↦ ⟨j.job,rfl⟩)).pre prepare

end Reference

end GroupOptimization.TrimodularIP.Nearby
