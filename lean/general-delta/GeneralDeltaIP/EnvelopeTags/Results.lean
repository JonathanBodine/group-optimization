import GeneralDeltaChallenges.EnvelopeTags
import GeneralDeltaIP.SignRegular.Results
import GeneralDeltaIP.Binary.Metric

/-! # Clearing a common coordinate basis in the images of vertex tags -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Matrix Module BinaryCode
open scoped Classical

private theorem coordinates {r : ℕ} (U : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    ∃ K : Finset (Fin r), K.card = finrank (ZMod 2) U ∧
      ∀ y : Fin r → ZMod 2, ∃ z ∈ U, ∀ k ∈ K, z k = y k := by
  let b := finBasis (ZMod 2) U
  let A := Matrix.of (U.subtype ∘ b)
  have eq : space A = U := by
    change Submodule.span (ZMod 2) (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  refine ⟨keys A, ?_, ?_⟩
  · rw [(basisResult A).2.2.2, rank_eq_finrank_span_row]
    exact congrArg (fun V : Submodule (ZMod 2) (Fin r → ZMod 2) ↦ finrank (ZMod 2) V) eq
  intro y
  obtain ⟨z, hz⟩ := (SignTable.order_bijective A).2 (y ∘ order A)
  refine ⟨z.val, eq.le z.property, ?_⟩
  intro k hk
  obtain ⟨j,rfl⟩ : k ∈ Set.range (order A) := by
    rw [order, Finset.range_orderEmbOfFin]
    exact hk
  exact congrFun hz j

theorem sparseTags : SparseTags := by
  intro m r F S
  let read : (Fin m → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) :=
    { toFun := fun x i ↦ x i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let U := (LinearMap.ker read).map F
  obtain ⟨K, card, clear⟩ := coordinates U
  have lift (i : ↥S) : ∃ x ∈ LinearMap.ker read, ∀ k ∈ K, F x k = F (point i.val) k := by
    obtain ⟨z, ⟨x,hx,rfl⟩, hz⟩ := clear (F (point i.val))
    exact ⟨x, hx, hz⟩
  choose x zero hit using lift
  refine ⟨Kᶜ, fun i ↦ point i.val - x i, ?_, ?_, ?_⟩
  · have loss : finrank (ZMod 2) (LinearMap.range read) ≤ S.card := by
      simpa only [finrank_pi, Fintype.card_coe] using
        (Submodule.finrank_le (LinearMap.range read))
    have rank := Binary.finrank_map_add_finrank_inf_ker (LinearMap.ker read) F
    have ker := Submodule.finrank_mono
      (inf_le_right : LinearMap.ker read ⊓ LinearMap.ker F ≤ LinearMap.ker F)
    have := F.finrank_range_add_finrank_ker
    have := read.finrank_range_add_finrank_ker
    have total := Finset.card_add_card_compl K
    rw [Fintype.card_fin] at total
    unfold U at card
    omega
  · intro i j
    have h : x i j.val = 0 := congrFun (LinearMap.mem_ker.mp (zero i)) j
    simp [h]
  intro i k hk
  apply Finset.mem_compl.mpr
  intro kept
  apply (Finset.mem_filter.mp hk).2
  rw [map_sub, Pi.sub_apply, hit i k kept, sub_self]

end GroupOptimization.GeneralDeltaIP.Envelope
