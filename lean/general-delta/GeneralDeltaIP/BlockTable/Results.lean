import GeneralDeltaIP.BlockTable.Rank

/-! # Constructing the table without changing any selected block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem buildTable : BuildTable := by
  intro ι C _ _ U p T f hf hb
  obtain ⟨I,hi,hp⟩ := choose_eq U (region p T)ᶜ
  have he := (Table.outside_rank hi hp).trans hf
  rw [← Fintype.card_coe] at he
  obtain ⟨h,E,hinj,hread⟩ := Table.factor (center U I) (readBits f)
    (restrictCoords (ZMod 2) (outside p T I))
    (fun _ hx ↦ Table.external_zero hi hp hb hx) he
  refine ⟨I,E,hi,hinj,fun x hx i ↦ congrFun (hread x hx) i,?_⟩
  intro c x hx
  let b : ↥T → ZMod 2 := fun d ↦ if d = c then f d x else 0
  have hm : b ∈ (center U I).map (readBits f) := by rw [h]; trivial
  obtain ⟨z,hz,he⟩ := hm
  exact Table.restore hb hi c hx hz (fun d ↦ congrFun he d)

end GroupOptimization.GeneralDeltaIP.Block
