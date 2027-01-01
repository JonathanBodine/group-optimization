import GeneralDeltaIP.AstraPotentials.Valid
import GeneralDeltaIP.AstraPotentials.LimitWords
import GeneralDeltaIP.AstraPotentials.Theorem

/-! # Theorems 15.4 and 16.1 from the original bounded systems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


open Certificates TrimodularIP.Program

theorem boundedReadings : BoundedReadings := by
  intro q g d
  let Ω := {P : Reads // P.good q}
  let U := fun i : Ω ↦ i.val
  let F := fun i ↦ (U i).pairs
  let N := fun i ↦ (F i).size
  let src := fun i ↦ (U i).input
  have w : Time N (fun i ↦ (src i).words) := Reads.words (P := U)
  let E := make N src w
  have a : Act E src := Act.arg _ rfl
  have j := mapAct a.fst a fun _ x ↦ inputCode (P := F) (Reads.inputCode (P := U) x)
  obtain ⟨v,t,o⟩ := Cluster.solve (P := fun i ↦ (F i).expand) q g d
    (fun i k ↦ ((F i).block k).system_valid (i.2 k).2) j
  choose X eq h using o
  have out := mapAct a.fst (actCongr t eq) fun _ x ↦ outputCode (P := F) (X := X) x
  obtain ⟨p,u,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i ↦ (U i).accepts g d) out
    (fun i ↦ ⟨fun _ ↦ Limits.graph _ _,fun k ↦ ((U i).J k).valid_iff (i.2 k).1,
      _,rfl,(F i).transport (h i)⟩)
  exact ⟨p,u,e,fun P b ↦ r ⟨P,b⟩⟩

theorem boundedPotentials : BoundedPotentials := by
  intro q g d
  let Ω := {P : Menus // P.good q}
  let U := fun i : Ω ↦ i.val
  let F := fun i ↦ (U i).cluster
  let N := fun i ↦ (F i).size
  let src := fun i ↦ (U i).input
  have w : Time N (fun i ↦ (src i).words) := Menus.words (P := U)
  let E := make N src w
  have a : Act E src := Act.arg _ rfl
  have j := mapAct a.fst a fun _ x ↦ Menus.inputCode (P := U) x
  have h (i : Ω) (k : Fin (F i).q) : ((F i).part k).Valid q := by
    have good := (i.2 k).2
    exact ⟨fun l ↦ scalar (good.costs l),good.consistent,good.packed⟩
  obtain ⟨v,t,o⟩ := Cluster.solve (P := F) q g d h j
  choose X eq hit using o
  obtain ⟨p,u,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i ↦ (U i).accepts g d) t
    (fun i ↦ ⟨fun _ ↦ Limits.graph _ _,fun k ↦ ((U i).J k).valid_iff (i.2 k).1,
      _,eq i,covers (hit i)⟩)
  exact ⟨p,u,e,fun P b ↦ r ⟨P,b⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
