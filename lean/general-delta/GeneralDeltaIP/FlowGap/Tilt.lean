import GeneralDeltaChallenges.FlowGap
import GeneralDeltaIP.FlowFixed.Results
import GeneralDeltaIP.FlowAnchor.Costs
import GeneralDeltaIP.FlowTables.MenuCode

/-! # Computing the scaled tie-breaking prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

def indices {k : ℕ} (U : Fin k → Menu G) (x : Pick U) : Value :=
  .vec k fun j ↦ .idx (x j).val

theorem travelCode {u v : Ω → Triple}
    (left : SP E (fun i ↦ .integerVector (u i)))
    (right : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (travel (u i) (v i))) := by
  simp only [travel,Int.cast_sum]
  refine left.len.sumQ fun _ l j ↦ ?_
  exact (((right.pull l).entry j).subQ ((left.pull l).entry j)).absQ.congr
    fun _ ↦ by simp

omit [AddCommGroup G] in
theorem spreadCode (data : SP E (fun i ↦ menus (T i) e))
    (p : SP E (fun i ↦ indices (T i) (x i))) :
    SP E (fun i ↦ .rat (spread (T i) (x i))) := by
  simp only [spread,Int.cast_sum]
  refine data.len.sumQ fun _ h j ↦ ?_
  have menu := (data.pull h).get (i := fun i ↦ i.2) j
  have idx := (p.pull h).get (i := fun i ↦ i.2) j
  have x := (menu.get (i := fun i ↦ x i.1 i.2) idx).fst
  exact menu.len.sumQ fun _ l k ↦
    travelCode (x.pull l) ((menu.pull l).get (i := fun i ↦ i.2) k).fst

omit [AddCommGroup G] in
theorem tiltCode (data : SP E (fun i ↦ menus (T i) e))
    (p : SP E (fun i ↦ indices (T i) (x i))) :
    SP E (fun i ↦ menus (tilted (T i) (x i)) e) := by
  have b := (spreadCode data p).addQ (Run.oneQ E)
  refine data.len.vec fun _ h j ↦ ?_
  have menu := (data.pull h).get (i := fun i ↦ i.2) j
  have idx := (p.pull h).get (i := fun i ↦ i.2) j
  have base := (menu.get (i := fun i ↦ x i.1 i.2) idx).fst
  refine menu.len.vec fun _ l k ↦ ?_
  have item := (menu.pull l).get (i := fun i ↦ i.2) k
  have dist := travelCode (base.pull l) item.fst
  have val := (((b.pull (l.trans h)).mulQ item.snd.snd).addQ dist)
  refine item.fst.both (item.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  exact val.congr fun _ ↦ by simp [tilted,recost]

end GroupOptimization.GeneralDeltaIP.Flow.Tables
