import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem triangleCells_aux_split [Fintype C] (p : E → C) (S : Set C)
    (x : E → ZMod 2) :
    ∑ c ∈ S.toFinset, (block p c).indicator x = (p ⁻¹' S).indicator x := by
  funext i
  rw [Finset.sum_apply]
  by_cases h : p i ∈ S
  · rw [Finset.sum_eq_single_of_mem (p i) (Set.mem_toFinset.mpr h)]
    · simp [block, h]
    exact fun j _ ne ↦ Set.indicator_of_notMem (show i ∉ block p j from Ne.symm ne) _
  rw [Set.indicator_of_notMem (show i ∉ p ⁻¹' S from h)]
  exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (show i ∉ block p j from
    fun eq ↦ h ((show p i = j from eq).symm ▸ Set.mem_toFinset.mp hj)) _

theorem triangleCells_aux_frame [Fintype E] [Fintype T] [Fintype C]
    (p : E → C) (X : BinarySpace E) (h : (E → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2))
    (cells : Pair.Cells X p h) :
    ∃ (F : GraphicFrame E T (Set.range p))
      (L : (E → ZMod 2) →ₗ[ZMod 2] ((T → ZMod 2) × (∀ c, Fin (F.dim c) → ZMod 2))),
      F.SmallCells ∧ (∀ i, (F.cell i).val = p i) ∧
      (∀ i, L (Pi.single i 1) = F.column i) ∧
      ∀ x z, L x = (z, 0) ↔ x ∈ X ∧ h x = z := by
  let n := finrank (ZMod 2) ((E → ZMod 2) ⧸ X)
  obtain ⟨q, inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show n ≤ finrank (ZMod 2) (Fin n → ZMod 2) by simp)
  let tag : E → Set.range p := Set.rangeFactorization p
  let pub := (h.comp X.subtype).comp X.subtype.leftInverse
  have agrees (x) (hx : x ∈ X) : pub x = h x := by
    have eq := LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr X.subtype_injective) (⟨x, hx⟩ : X)
    exact congrArg (h.comp X.subtype) eq
  let d := LinearMap.pi fun c : Set.range p ↦
    (q.comp X.mkQ).comp (Shared.Device.keep (block p c.val))
  have vanishes (x) : d x = 0 ↔ x ∈ X := by
    have atCell (c : Set.range p) : d x c = 0 ↔ (block p c.val).indicator x ∈ X := by
      change q (X.mkQ _) = 0 ↔ _
      rw [map_eq_zero_iff _ inj]
      exact Submodule.Quotient.mk_eq_zero X
    constructor
    · intro eq
      have split := triangleCells_aux_split tag Set.univ x
      simp only [Set.toFinset_univ, Set.preimage_univ, Set.indicator_univ] at split
      rw [← split]
      refine X.sum_mem fun c _ ↦ ?_
      rw [show block tag c = block p c.val from Set.ext fun _ ↦ Subtype.ext_iff]
      exact (atCell c).mp (congrFun eq c)
    exact fun hx ↦ funext fun c ↦ (atCell c).mpr (cells.1 {c.val} x hx)
  let L := pub.prod d
  have spec (x z) : L x = (z, 0) ↔ x ∈ X ∧ h x = z := by
    change (pub x, d x) = (z, 0) ↔ _
    rw [Prod.mk.injEq, vanishes]
    exact ⟨fun a ↦ ⟨a.2, (agrees x a.2).symm.trans a.1⟩,
      fun a ↦ ⟨(agrees x a.1).trans a.2, a.1⟩⟩
  have ev (x) : ∑ i, pub x i = 0 :=
    cells.2.1 _ (X.subtype.leftInverse x).property
  let F : GraphicFrame E T (Set.range p) := {
    cell := tag
    onto := Set.rangeFactorization_surjective
    dim := fun _ ↦ n
    column := fun e ↦ L (Pi.single e 1)
    even := fun _ ↦ ev _
    privatePart := by
      intro e c ne
      have off : e ∉ block p c.val := fun eq ↦ ne (Subtype.ext eq)
      have eq : (block p c.val).indicator (Pi.single e (1 : ZMod 2)) = 0 := by
        funext i
        by_cases hi : i = e
        · subst i; rw [Set.indicator_of_notMem off]; rfl
        simp [Set.indicator, hi]
      change q (X.mkQ ((block p c.val).indicator _)) = 0
      rw [eq, map_zero, map_zero] }
  refine ⟨F, L, ?_, fun _ ↦ rfl, fun _ ↦ rfl, spec⟩
  intro c
  obtain ⟨S, size, bound⟩ := cells.2.2 c.val
  rw [Nat.card_coe_set_eq] at size
  refine ⟨S, size, fun Y sub zero ↦ ?_⟩
  let x : E → ZMod 2 := ∑ e ∈ Y, Pi.single e 1
  have eq : ∑ e ∈ Y, F.column e = L x := (map_sum L _ _).symm
  rw [eq] at zero ⊢
  have hx := (vanishes x).mp zero
  change support (pub x) ⊆ S
  rw [agrees x hx]
  apply bound _ hx
  intro e he
  by_contra miss
  apply he
  unfold x
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne ?_ _
  exact fun same ↦ miss (same.symm ▸ congrArg Subtype.val (sub i hi))

end GroupOptimization.DeltaModularIP.Reduction
end
