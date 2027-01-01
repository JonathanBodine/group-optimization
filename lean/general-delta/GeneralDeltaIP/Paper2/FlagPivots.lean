import GeneralDeltaIP.Paper2.FlagSpan

/-! # Greedy compatible column bases, with the second basis ordered independently -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open IP

namespace Chart

def make {H : Matrix (Fin h) (Fin n) ℤ} {I : Fin h → Fin n}
    (p : Presents H X) (ok : OddPivot.valid H I) : Chart X h where
  I := I
  A := OddPivot.chart H I
  pivot := (ofPivot ok).pivot
  span := (ofPivot ok).span.trans p.2

def start {H : Matrix (Fin h) (Fin n) ℤ} (p : Presents H X) : Chart X h :=
  make (I := Normal.cols p.1) p (Normal.unit p.1).ne_zero

variable (C : Chart X h)

theorem unit (i j) : C.A i (C.I j) = if i = j then 1 else 0 := by
  change C.A.submatrix id C.I i j = _
  rw [C.pivot,Matrix.one_apply]

theorem inj : Function.Injective C.I := by
  intro i j eq
  by_contra ne
  have := congrArg (C.A i) eq
  simp [C.unit,ne] at this

def pins := Finset.univ.image C.I

theorem mem_pins (i) : i ∈ C.pins ↔ ∃ j, C.I j = i := by simp [pins]

theorem card_pins : C.pins.card = h := by
  rw [pins,card_image_of_injective _ C.inj,card_univ,Fintype.card_fin]

variable {K : Matrix (Fin k) (Fin n) ℤ} (p : Presents K Y)

def extendCols := Greedy.order (overQ K)ᵀ C.pins (Normal.rank p.1)

theorem extend_ok : OddPivot.valid K (C.extendCols p) := by
  unfold OddPivot.valid
  rw [← det_transpose,transpose_submatrix,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ (Normal.rank p.1)).2

def second := make p (C.extend_ok p)

theorem included (sub : X ≤ Y) (i : Fin h) : ∃ t, (C.second p).I t = C.I i := by
  let V := (overQ K)ᵀ
  change C.I i ∈ Set.range (Greedy.order V C.pins (Normal.rank p.1))
  rw [(Greedy.order_spec V _ (Normal.rank p.1)).1]
  apply (Greedy.extend_spec V C.pins).1
  by_contra out
  have mem : C.A i ∈ Cap.rowSpace K := p.2.ge (sub (C.row i))
  rw [rowSpace_eq_range] at mem
  obtain ⟨u,hu⟩ := mem
  have ev (j) : u ⬝ᵥ V j = C.A i j := by
    rw [mulVecLin_apply,mulVec_transpose] at hu
    exact congrFun hu j
  have hV : V (C.I i) ∈ Greedy.span V (Greedy.basis V C.pins) := by
    rw [(Greedy.basis_spec V C.pins).2.2]
    exact Greedy.subset_span _ ((C.mem_pins _).mpr ⟨_,rfl⟩)
  have kill : ∀ v ∈ Greedy.span V (Greedy.basis V C.pins), u ⬝ᵥ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      obtain ⟨a,rfl⟩ := (C.mem_pins _).mp ((Greedy.basis_spec V _).1 hj)
      have ne : i ≠ a := fun eq ↦ out (eq.symm ▸ hj)
      rw [ev,C.unit,ite_eq_right ne]
    | zero => exact dotProduct_zero _
    | add _ _ _ _ hu hv => rw [dotProduct_add,hu,hv,add_zero]
    | smul _ _ _ hu => rw [dotProduct_smul,hu,smul_zero]
  have := kill _ hV
  simp [ev,C.unit] at this

def rest := univ.filter fun t ↦ (C.second p).I t ∉ C.pins

theorem card_rest (sub : X ≤ Y) : (C.rest p).card = k-h := by
  let S := univ.filter fun t ↦ (C.second p).I t ∈ C.pins
  have img : S.image (C.second p).I = C.pins := by
    ext i
    constructor
    · rintro hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ht).2
    · intro hi
      obtain ⟨j,rfl⟩ := (C.mem_pins i).mp hi
      obtain ⟨t,ht⟩ := C.included p sub j
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht.symm ▸ hi⟩,ht⟩
  have eq : S.card = h := by
    rw [← card_image_of_injective S (C.second p).inj,img,C.card_pins]
  have sum : S.card + (C.rest p).card = k := by
    exact (card_filter_add_card_filter_not (s := univ) (fun t ↦ (C.second p).I t ∈ C.pins)).trans (card_fin _)
  omega

def build (sub : X ≤ Y) : Frame X Y h k (k-h) where
  A := C
  B := C.second p
  J := (C.rest p).orderEmbOfFin (C.card_rest p sub)
  inj := ((C.rest p).orderEmbOfFin (C.card_rest p sub)).injective
  sub := sub
  nested := C.included p sub
  apart := by
    intro i j he
    have mem := orderEmbOfFin_mem (C.rest p) (C.card_rest p sub) j
    exact (mem_filter.mp mem).2 ((C.mem_pins _).mpr ⟨i,he⟩)
  cover := by
    intro t
    by_cases ht : (C.second p).I t ∈ C.pins
    · exact Or.inl ((C.mem_pins _).mp ht)
    right
    change t ∈ Set.range ((C.rest p).orderEmbOfFin (C.card_rest p sub))
    rw [range_orderEmbOfFin]
    exact mem_filter.mpr ⟨mem_univ _,ht⟩
  dim := Nat.add_sub_of_le (by rw [← C.dim,← p.dim]; exact Submodule.finrank_mono sub)

end Chart
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
