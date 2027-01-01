import GeneralDeltaIP.Paper3.TutteChart

/-!
# Reading a minimal nonregular minor in a basis
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical

variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

theorem labelled {E : Type} [Fintype E] (U : Space E) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (e : I ⊕ J ≃ E)
      (B : Matrix I J (ZMod 2)), graph B = Replication.copies U e := by
  obtain ⟨P⟩ := Wing.chart_exists U Set.univ
  let I := ↥P.slots
  let J := ↥(P.slotsᶜ)
  let e : I ⊕ J ≃ E := Equiv.Set.sumCompl P.slots
  let B : Matrix I J (ZMod 2) := Matrix.of fun i j ↦ P.row i.val j.val
  refine ⟨I,J,inferInstance,inferInstance,e,B,le_antisymm ?_ ?_⟩
  · apply graph_le
    intro i
    refine ⟨P.row i.val,P.mem i i.property,?_⟩
    change P.row i.val ∘ e = _
    funext v
    cases v with
    | inl a =>
      change P.row i.val a.val = word B i (.inl a)
      simp [P.entry _ i.property _ a.property,word,eq_comm]
      rw [show i.val = a.val ↔ i = a from Subtype.val_inj]
      split <;> simp [*]
    | inr j => rfl
  rintro _ ⟨z,hz,rfl⟩
  change z ∘ e ∈ graph B
  have decomp : z = ∑ i : I, z i.val • P.row i.val := by
    apply (P.basis z).unique ⟨hz,Set.subset_univ _,fun _ _ ↦ rfl⟩
    refine ⟨U.sum_mem (fun i _ ↦ U.smul_mem _ (P.mem _ i.property)),Set.subset_univ _,?_⟩
    rintro a ⟨_,ha⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem (⟨a,ha⟩ : I) (Finset.mem_univ _)]
    · simp [P.entry a ha a ha]
    intro i _ ne
    simp [P.entry i.val i.property a ha,show i.val ≠ a from fun eq ↦ ne (Subtype.ext eq)]
  rw [mem_graph]
  intro j
  change z j.val = ∑ i : I, z i.val * P.row i.val j.val
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun decomp j.val

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
