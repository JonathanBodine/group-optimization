import GeneralDeltaIP.AstraDisk.Coded

/-! # Reindexing the dual incidence certificate on precisely the retained edges -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph
open scoped Classical

namespace Book
open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {E V F : Type} {m n : ℕ} {a b : E → V} {p : Fin (m+1) → V}
    {c d : E → F} {q : Fin (m+1) → F}
    {L : List (Record (E ⊕ Fin (m+1)) (F ⊕ Unit))} {x : F ⊕ Unit}
    {U W D : Set Sphere}
    {H : Set E} {v : Fin (n+1) → V} {r : Fin (n+1) → E} {A : Set V} {t : Bits F}

lemma restrictWitness [Fintype E] (h : Faces.Witness a b H p c d q) :
    Faces.Witness (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) univ p
      (c ∘ Subtype.val) (d ∘ Subtype.val) q := by
  constructor
  · intro z s
    let w := extend Subtype.val z (fun _ ↦ 0)
    have eq : w ∘ Subtype.val = z := funext (Subtype.val_injective.extend_apply z (fun _ ↦ 0))
    have dot (x : Bits V) :
        Surface.word (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) univ x ⬝ᵥ z =
        Surface.word a b H x ⬝ᵥ w := by
      change univ.indicator (Clique.cuts _ _ x) ⬝ᵥ z = H.indicator (Clique.cuts _ _ x) ⬝ᵥ w
      rw [indicator_univ]
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro e out
        rw [indicator_of_notMem (show e ∉ H from fun m ↦ out ⟨⟨_,m⟩,rfl⟩),zero_mul]
      intro e
      rw [indicator_of_mem e.property,←eq]
      rfl
    have base := h.law w s
    unfold Faces.cycle at base ⊢
    simp only [dot]
    rw [base]
    simp only [Faces.sides,mem_univ,forall_const,←eq,comp_apply,Subtype.forall]
  intro x g same
  obtain ⟨b,k,l⟩ := h.around x g (fun e m ↦ same ⟨e,m⟩ trivial)
  exact ⟨b,fun e _ ↦ k e e.property,l⟩

def retained (r : Fin (n+1) → E) (m : range r ⊆ H) (i : Fin (n+1)) : H :=
  ⟨r i,m (mem_range_self _)⟩

lemma restrictPage (g : Carve.Page a b H p c d q v r t A) :
    Carve.Page (a ∘ Subtype.val : H → V) (b ∘ Subtype.val) univ p
      (c ∘ Subtype.val) (d ∘ Subtype.val) q v (retained r g.row.sub) t A := by
  refine ⟨⟨g.row.points,fun _ _ e ↦ g.row.labels (congrArg Subtype.val e),
    subset_univ _,g.row.join⟩,g.sep,⟨g.col.base,?_⟩,⟨g.reg.dis,?_⟩,g.base⟩
  · intro e _
    change t (c e) ≠ t (d e) ↔ _
    rw [g.col.cross e e.property]
    exact ⟨fun ⟨i,k⟩ ↦ ⟨i,Subtype.ext k⟩,fun ⟨i,k⟩ ↦ ⟨i,congrArg Subtype.val k⟩⟩
  exact fun v hv e _ ↦ g.reg.inc v hv e e.property

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
