import GeneralDeltaIP.SiteOracle.Machine
import GeneralDeltaIP.StepCode.Calls

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

open TrimodularIP.Margin TrimodularIP.Program SitePricing

theorem siteOracle : SiteOracle := by
  intro Ω src g n k p D h L γ a seed arg val lab tags target valid order
  have one : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp seed
  have input := bitData_iff.mp arg
  obtain ⟨r,H,mat,cert⟩ := equations (D := D) one input
  let J := fun i ↦ request (D i) (h i) (L i) (γ i) (a i) (H i)
  have enc := call (L := L) (D := D) (γ := γ) (h := h) (H := H) (a := a)
    one input (bitData_iff.mp val) (bitData_iff.mp lab) (bitData_iff.mp tags) (bitData_iff.mp target) mat
  have solve : Procedure src (fun i ↦ (J i).optimal (D i).I (-(D i).w)) := by
    obtain ⟨q,d,e,run⟩ := regularBase 1 g
    exact Procedure.pre ⟨q,d,e,fun i ↦ run (J i)
      (ready (valid i) (h i) (L i) (γ i) (a i) (order i) (cert i)) (D i).I (-(D i).w)⟩ enc
  have eq (i x) : (J i).feasible (D i).I x ↔
      (D i).accepts (h i) x ∧ Gain.label (γ i) x = a i :=
    SitePricing.feasible (valid i) (h i) (L i) (γ i) (a i) (cert i) x
  have run : Procedure src (fun i out ↦ ∃ res : Site.Result (n i), out = res.input ∧
      (D i).Optimal (h i) (fun x ↦ Gain.label (γ i) x = a i) res) := by
    refine StepCode.dispatch (Y := fun i ↦ Fin (n i) → ℤ)
      (pack := fun _ ↦ Value.integerVector) solve ?_ ?_
    · intro Ξ π x code good
      have yes : Binary src (fun _ ↦ .bit true) := Act.bool one.fst true
      refine ((yes.pull π).pair code).result fun i ↦ ⟨⟨true,x i⟩,rfl,?_⟩
      have accepted := (eq _ _).mp (good i).1
      refine ⟨⟨fun _ ↦ ⟨x i,accepted⟩,fun _ ↦ rfl⟩,fun _ ↦ accepted.1,
        fun _ ↦ accepted.2,fun y hy ha ↦ ?_⟩
      apply neg_le_neg_iff.mp
      rw [← neg_dotProduct,← neg_dotProduct]
      exact (good i).2 y ((eq _ _).mpr ⟨hy,ha⟩)
    intro Ξ π missing
    have no : Binary src (fun _ ↦ .bit false) := Act.bool one.fst false
    have zero : Binary src (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) := by
      refine Binary.map one input fun _ u ↦ u.snd.fst.len.vector fun F _ _ ↦ ?_
      exact (Run.zeroQ F).congr fun _ ↦ by simp
    refine ((no.pair zero).pull π).result fun i ↦ ⟨⟨false,0⟩,rfl,?_⟩
    have bad x hx ha : False := missing i ⟨x,(eq _ _).mpr ⟨hx,ha⟩⟩
    exact ⟨⟨fun h ↦ (by cases h),fun ⟨x,hx,ha⟩ ↦ (bad x hx ha).elim⟩,fun h ↦ (by cases h),
      fun h ↦ (by cases h),fun x hx ha ↦ (bad x hx ha).elim⟩
  obtain ⟨_,program,proof⟩ := Procedure.iff_binary.mp run
  choose res code ok using proof
  exact ⟨res,bitData_iff.mpr (program.congr code),ok⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
