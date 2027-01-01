import GeneralDeltaIP.Paper3.Interfaces
import GeneralDeltaIP.Replication.Read

/-! # Gluing one more regular piece, allowing overlaps in the old coordinates -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Replication Module
open scoped Classical

variable {E I : Type} (m : I → ℕ) (a : ∀ i, Fin (m i) → E) (B : I → Type)
  (V : ∀ i, Space (Fin (m i) ⊕ B i)) (U : Space E) (J : Set I)

theorem mem_attached {x : Bits (E ⊕ Σ i, B i)} :
    x ∈ attached m a B V J U ↔
      (∀ i ∈ J, x ∘ labels m a B i ∈ V i) ∧ x ∘ Sum.inl ∈ U := by
  simp only [attached, pieces, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem attached_empty : attached m a B V ∅ U =
    Binary.directSum U (⊤ : Space (Σ i, B i)) := by
  ext x
  simp [mem_attached, mem_directSum]

def take_new (i : I) : (E ⊕ Σ j, B j) → ((Fin (m i) ⊕ B i) ⊕ (E ⊕ Σ j, B j))
  | .inl e => .inr (.inl e)
  | .inr ⟨j,b⟩ => if h : j = i then .inl (.inr (h ▸ b)) else .inr (.inr ⟨j,b⟩)

theorem attached_insert (i : I) (hi : i ∉ J) :
    attached m a B V (insert i J) U =
      copies (matching (V i) (attached m a B V J U) Sum.inl (Sum.inl ∘ a i))
        (take_new (E := E) m B i) := by
  ext x
  rw [mem_attached]
  constructor
  · rintro ⟨hx, hu⟩
    let v := x ∘ labels m a B i
    let w := Sum.elim v x
    have old : x ∈ attached m a B V J U :=
      (mem_attached _ _ _ _ _ _).mpr
        ⟨fun j hj ↦ hx j (Set.mem_insert_of_mem _ hj), hu⟩
    refine mem_copies.mpr ⟨w, mem_matching.mpr
      ⟨mem_directSum.mpr ⟨hx i (Set.mem_insert _ _), old⟩, fun _ ↦ rfl⟩, ?_⟩
    funext e
    change w (take_new m B i e) = x e
    rcases e with e | ⟨j, b⟩
    · rfl
    by_cases h : j = i
    · subst j
      simp [take_new, w, v, labels]
    simp [take_new, h, w]
  intro hx
  obtain ⟨w, hw, rfl⟩ := mem_copies.mp hx
  obtain ⟨hv, equal⟩ := mem_matching.mp hw
  obtain ⟨fresh, old⟩ := mem_directSum.mp hv
  obtain ⟨hp, hu⟩ := (mem_attached _ _ _ _ _ _).mp old
  refine ⟨?_, hu⟩
  rintro j (rfl | hj)
  · convert fresh using 1
    funext e
    rcases e with k | b
    · exact (equal k).symm
    change w (take_new m B j (labels m a B j (.inr b))) = _
    simp [labels, take_new]
  have ne : j ≠ i := fun he ↦ hi (he ▸ hj)
  convert hp j hj using 1
  funext e
  rcases e with k | b
  · rfl
  change w (take_new m B i (labels m a B j (.inr b))) = _
  simp [labels, take_new, ne]

theorem regular_attachment [Fintype E] [Fintype I] [∀ i, Fintype (B i)]
    (hr : Regular U) (hs : ∀ i, m i ≤ 3) (he : parityConstraints m a U)
    (hv : ∀ i, Regular (V i)) (hi : ∀ i, evenInterface (V i)) :
    Regular (attached m a B V J U) := by
  induction J, J.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [attached_empty]
    apply hr.directSum
    apply regularDistance_eq_zero_iff.mp
    have bound := regularDistance_le_corank (⊤ : Space (Σ i, B i))
    rw [finrank_top, finrank_pi, Nat.sub_self] at bound
    exact Nat.eq_zero_of_le_zero bound
  | @insert i J hout _ ih =>
    rw [attached_insert _ _ _ _ _ _ _ hout]
    apply Replication.regular
    apply match_even _ (hv i) ih (hs i) (hi i)
    intro x hx
    exact he i _ ((mem_attached _ _ _ _ _ _).mp hx).2

end GroupOptimization.GeneralDeltaIP.Paper.S3
