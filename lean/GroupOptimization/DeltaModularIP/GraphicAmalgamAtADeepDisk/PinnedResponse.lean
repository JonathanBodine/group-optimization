import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.PinnedResponseHelpers
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairIdentify

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

/-! ## Responses in the proof of Theorem 9.10 -/

variable {𝓘 : Type}

private theorem pinnedResponse_aux_graph (S : System E Θ) (ι : Bits Θ →ₗ[ZMod 2] Bits 𝓘)
    (shift : ∀ a, ι a = 0 → Sum.elim (0 : Bits E) a ∈ S)
    (Q : Set E) (B : Set (E ⊕ 𝓘)) (hB : CoordinateBasis (specializedExterior S ι) B)
    (inputs : range Sum.inr ⊆ B) :
    (projectTo (pin S (Sum.inl '' (Sum.inl ⁻¹' B))) Q : Set (Bits (Q ⊕ Θ))) =
      range fun a ↦ Sum.elim (basisResponse Q hB (ι a)) a := by
  let X := specializedExterior S ι
  let e : X ≃ Bits B := Equiv.ofBijective _ hB
  let datum (a : Bits Θ) (b : B) := Sum.elim (0 : Bits E) (ι a) b.val
  let word (a : Bits Θ) := e.symm (datum a)
  have onBasis (a) (b : B) : (word a).val b.val = datum a b :=
    congrFun (e.apply_symm_apply (datum a)) b
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨mem,zero⟩ := PairRepair.mem_cut.mp hx
    let a := Relations.marks E Θ x
    let u : X := ⟨Sum.elim (Relations.phys E Θ x) (ι a),x,mem,rfl⟩
    have unique : u = word a := by
      apply e.eq_symm_apply.mpr
      funext b
      rcases b with ⟨i | j,h⟩
      · exact zero _ ⟨i,h,rfl⟩
      rfl
    refine ⟨a,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Subtype.val unique.symm) (.inl i.val)
    | inr j => rfl
  rintro _ ⟨a,rfl⟩
  obtain ⟨x,hx,eq⟩ := (word a).property
  let a' := Relations.marks E Θ x
  have same : ι a' = ι a := by
    funext i
    exact (congrFun eq (.inr i)).trans (onBasis a ⟨_,inputs (Set.mem_range_self i)⟩)
  have mem : Sum.elim (Relations.phys E Θ x) a ∈ S := by
    have add := S.add_mem hx (shift (a - a') (by rw [map_sub,same,sub_self]))
    have eq' : x + Sum.elim (0 : Bits E) (a - a') = Sum.elim (Relations.phys E Θ x) a := by
      funext i
      cases i with
      | inl i => exact add_zero _
      | inr j =>
        change a' j + (a j - a' j) = a j
        exact add_sub_cancel _ _
    exact eq' ▸ add
  refine ⟨_,PairRepair.mem_cut.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (congrFun eq (.inl i)).trans (onBasis a ⟨_,hi⟩)
  funext i
  cases i with
  | inl i => exact congrFun eq (.inl i.val)
  | inr j => rfl

/-- Theorem 9.10, assertion (R). For every coordinate basis containing the inputs
and missing Q, pinning its physical elements and retaining Q gives the graph of
the response to the specialized potentials. -/
theorem pinnedResponse [Fintype E] [Fintype Θ] [Fintype 𝓘]
    (Ssp : System E Θ) (hfree : Free Ssp) (hinv : TranslationInvariant Ssp)
    (ι : Bits Θ →ₗ[ZMod 2] Bits 𝓘) (honto : Surjective ι)
    (hker : ∀ a, ι a = 0 ↔ ∃ c, ∀ i, a i = c)
    (Q : Set E) (B : Set (E ⊕ 𝓘)) (hB : CoordinateBasis (specializedExterior Ssp ι) B)
    (hinputs : range Sum.inr ⊆ B) (hmiss : Disjoint B (Sum.inl '' Q)) :
    let P : Set E := Sum.inl ⁻¹' B
    (projectTo (pin Ssp (Sum.inl '' P)) Q : Set (Bits (Q ⊕ Θ))) =
      range fun a ↦ Sum.elim (basisResponse Q hB (ι a)) a := by
  exact pinnedResponse_aux_graph Ssp ι (pinnedResponse_aux_shift Ssp hinv ι hker) Q B hB hinputs

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
