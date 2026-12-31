import GeneralDeltaChallenges.TransportGap
import GeneralDeltaIP.TransportPairs.Results

/-! # Why no cap equation is needed before the two systems are composed -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transport

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T T' : Relations.Rel E M} {Q Q' : Relations.Rel F (M ⊕ N)}
    {m n k r t : ℕ}

theorem capLaws : CapLaws := by
  intro F M N _ _ _ Q b y z
  let X := Sum.elim b (Sum.elim y z)
  let u := cap F M N 1 0
  let v := cap F M N 0 1
  have eq : Submodule.span (ZMod 2) {u,v} =
      Submodule.span (ZMod 2) {u} ⊔ Submodule.span (ZMod 2) {v} := by
    rw [← Submodule.span_union]
    congr 1
  have single (w : Bits (F ⊕ (M ⊕ N))) :
      X ∈ dual (Submodule.span (ZMod 2) {w}) ↔ w ⬝ᵥ X = 0 := by
    refine ⟨fun mem ↦ mem_dual.mp mem w (Submodule.subset_span rfl),fun dot ↦ mem_dual.mpr ?_⟩
    intro a ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [smul_dotProduct,dot,smul_zero]
  change X ∈ dual (Q ⊔ Submodule.span (ZMod 2) {u,v}) ↔ _
  rw [eq,dual_sup,dual_sup,Submodule.mem_inf,Submodule.mem_inf,single,single]
  simp [u,v,X,cap,dotProduct,Fintype.sum_sum_type]

theorem dropCaps : DropCaps := by
  intro E F M N _ _ _ T Q et eq
  ext x
  let a := phys E F (phys (E ⊕ F) N x)
  let b := marks E F (phys (E ⊕ F) N x)
  let z := marks (E ⊕ F) N x
  have split : Sum.elim (Sum.elim a b) z = x := by
    unfold a b z
    rw [expand,expand]
  rw [← split,seriesSpec,seriesSpec]
  constructor
  · rintro ⟨y,hy,hq⟩
    exact ⟨y,hy,((capLaws ..).mp hq).1⟩
  rintro ⟨y,hy,hq⟩
  have anc : (∑ i, y i) = 0 := et _ hy
  have both := eq _ hq
  rw [Fintype.sum_sum_type] at both
  change (∑ i, y i) + (∑ j, z j) = 0 at both
  rw [anc,zero_add] at both
  exact ⟨y,hy,(capLaws ..).mpr ⟨hq,anc,both⟩⟩

theorem gapTransfer_of_series (glue' : GapSeries) : GapTransfer := by
  intro E F M N _ _ _ _ T Q R d e k shift const even close eq pairs near
  rw [glue' T Q d e shift const,close,dropCaps _ _ even eq]
  exact seriesRepair _ _ k 0 near ⟨_,eq,pairs,(distance_self _).le⟩

end GroupOptimization.GeneralDeltaIP.Transport
