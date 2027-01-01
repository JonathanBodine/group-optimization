import GeneralDeltaIP.AstraPotentials.Program
import GeneralDeltaIP.AstraPotentials.Expand

/-! # Theorem 15.4. One list for arbitrary bounded-arity reading labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

open Certificates TrimodularIP.Program

theorem twoVariable : TwoVariable := by
  intro q g d
  let Ω := {P : Pairs // ∀ i, (P.block i).packed q}
  let F := fun i : Ω ↦ i.val
  let N := fun i ↦ (F i).size
  let src := fun i ↦ (F i).input
  have w : Time N (fun i ↦ (src i).words) := size_bound (P := F)
  let E := make N src w
  have a : Act E src := Act.arg _ rfl
  have j := mapAct a.fst a fun _ x ↦ inputCode (P := F) x
  obtain ⟨v,t,o⟩ := Cluster.solve (P := fun i ↦ (F i).expand) q g d
    (fun i k ↦ ((F i).block k).system_valid (i.2 k)) j
  choose X eq h using o
  have out := mapAct a.fst (actCongr t eq) fun _ x ↦ outputCode (P := F) (X := X) x
  obtain ⟨p,u,e,r⟩ := Act.finish (N := N) (src := src) (h := w)
    (accept := fun i y ↦ ∃ Y, y = .list (F i).code Y ∧ (F i).hits g d Y) out
    (fun i ↦ ⟨_,rfl,(F i).transport (h i)⟩)
  exact ⟨p,u,e,fun P b ↦ r ⟨P,b⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
