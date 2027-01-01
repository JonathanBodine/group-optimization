import GeneralDeltaIP.Paper3.Parity
import GeneralDeltaIP.Paper3.AttachmentStep
import GeneralDeltaIP.Paper3.Cells
import GeneralDeltaIP.Paper3.Exclusion

/-! # Regular-piece attachment and the three reductions of Proposition 3.7 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Replication

variable {E I : Type} (m : I → ℕ) (a : ∀ i, Fin (m i) → E) (B : I → Type)
  (V : ∀ i, Space (Fin (m i) ⊕ B i)) (U : Space E)

theorem admits_lifts (he : parityConstraints m a U) (hv : ∀ i, evenInterface (V i)) :
    U ≤ (pieces m a B V Set.univ).map (read (ZMod 2) Sum.inl) := by
  intro x hx
  choose y hy eq using fun i ↦ (hv i (x ∘ a i)).mpr (he i x hx)
  let z : Bits (E ⊕ Σ i, B i) := Sum.elim x (fun p ↦ y p.1 (.inr p.2))
  have mem : z ∈ attached m a B V Set.univ U := by
    refine (mem_attached _ _ _ _ _ _).mpr ⟨?_, hx⟩
    intro i _
    have same : z ∘ labels m a B i = y i := by
      funext j
      cases j with
      | inl j => exact (eq i j).symm
      | inr => rfl
    exact same.symm ▸ hy i
  exact ⟨z, mem.1, rfl⟩

theorem copy_attachment (he : parityConstraints m a U) (hv : ∀ i, evenInterface (V i)) :
    copies (attached m a B V Set.univ U) Sum.inl = U := by
  apply le_antisymm
  · rintro _ ⟨_, h, rfl⟩
    exact h.2
  intro x hx
  obtain ⟨y, hy, rfl⟩ := admits_lifts m a B V U he hv hx
  exact ⟨y, ⟨hy, hx⟩, rfl⟩

theorem attachment : Attachment := by
  intro E I _ _ U m a B _ V hs _ he hr hv
  constructor
  · have h := regularDistance_copies_le Sum.inl (attached m a B V Set.univ U)
    rwa [copy_attachment m a B V U he hv] at h
  obtain ⟨W, hw, hw', hd⟩ := parity_repair U m a hs he
  have hl := admits_lifts m a B V U he hv
  have hl' := admits_lifts m a B V W hw' hv
  apply regularDistance_le_iff.mpr
  refine ⟨_, regular_attachment m a B V W Set.univ hw hs hw' hr hv, ?_⟩
  rw [attached, attached, distance_eq_max_deficit,
    deficit_inf_comap_of_le_map _ _ hl hl', deficit_inf_comap_of_le_map _ _ hl' hl,
    ← distance_eq_max_deficit]
  exact hd

theorem structuralReductions : StructuralReductions :=
  ⟨attachment, internalCells, compressionStability⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
