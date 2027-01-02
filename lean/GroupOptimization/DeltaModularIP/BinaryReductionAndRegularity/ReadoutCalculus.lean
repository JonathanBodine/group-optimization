import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReadoutCalculusHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section ReadoutLemmas

open Relations PairRepair

variable {O X Y : Type}

variable [Fintype O]

private theorem readoutCalculus_aux_pin (S : ReadoutRelation E O) (h : PairGen S) (o : O) :
    PairGen (GroupOptimization.DeltaModularIP.pin S {.inr o}) := by
  have p := pinMarks S {o} h
  rw [Set.image_singleton] at p
  exact p

private theorem readoutCalculus_aux_sum (S : ReadoutRelation E (O ⊕ Fin 2)) (h : PairGen S) :
    PairGen (sumOutputs S) ∧ PairGen (equateAndDrop S) := by
  let g : ((O ⊕ Fin 2) → ZMod 2) →ₗ[ZMod 2] ((O ⊕ Unit) → ZMod 2) :=
    LinearMap.pi (Sum.elim (fun o ↦ LinearMap.proj (.inl o))
      (fun _ ↦ LinearMap.proj (.inr 0) + LinearMap.proj (.inr 1)))
  have hg : PairGen (sumOutputs S) := by
    unfold sumOutputs
    refine readoutCalculus_aux_map S _ g (fun _ _ ↦ rfl) ?_ ?_ h
    · intro x
      funext i
      cases i <;> rfl
    · intro x
      let p : O ⊕ Fin 2 → O ⊕ Unit := Sum.map id (fun _ ↦ ())
      have sub : support (g x) ⊆ p '' support x := by
        rintro (o | ⟨⟩) hit
        · exact ⟨.inl o, hit, rfl⟩
        · change x (.inr 0) + x (.inr 1) ≠ 0 at hit
          by_cases h₀ : x (.inr 0) = 0
          · rw [h₀, zero_add] at hit
            exact ⟨.inr 1, hit, rfl⟩
          · exact ⟨.inr 0, h₀, rfl⟩
      exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  refine ⟨hg, ?_⟩
  unfold equateAndDrop
  refine readoutCalculus_aux_map _ _ (read (ZMod 2) Sum.inl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) ?_ (readoutCalculus_aux_pin _ hg _)
  exact fun x ↦ Set.ncard_le_ncard_of_injOn Sum.inl (fun _ hi ↦ hi) Sum.inl_injective.injOn

omit [Fintype E] in
private theorem readoutCalculus_aux_product [Fintype X] [Fintype Y]
    (S : ReadoutRelation E O) (R : ReadoutRelation X Y)
    (h : PairGen S) (k : PairGen R) : PairGen (relationProduct S R) := by
  intro D
  let U := Relations.attainable S (Sum.inl ⁻¹' D)
  let V := Relations.attainable R (Sum.inr ⁻¹' D)
  let W := Relations.attainable (relationProduct S R) D
  have join (a) (ha : a ∈ U) (b) (hb : b ∈ V) : Sum.elim a b ∈ W := by
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨mx, zx⟩ := mem_cut.mp hx
    obtain ⟨my, zy⟩ := mem_cut.mp hy
    let z : (E ⊕ X) ⊕ (O ⊕ Y) → ZMod 2 :=
      Sum.elim (Sum.elim (phys E O x) (phys X Y y)) (Sum.elim (marks E O x) (marks X Y y))
    have mem : z ∈ relationProduct S R := by
      have ex : read (ZMod 2) (Sum.map Sum.inl Sum.inl) z = x :=
        funext fun i ↦ by cases i <;> rfl
      have ey : read (ZMod 2) (Sum.map Sum.inr Sum.inr) z = y :=
        funext fun i ↦ by cases i <;> rfl
      exact ⟨Submodule.mem_comap.mpr (ex.symm ▸ mx), Submodule.mem_comap.mpr (ey.symm ▸ my)⟩
    refine ⟨z, mem_cut.mpr ⟨mem, ?_⟩, rfl⟩
    rintro _ ⟨(e | e), he, rfl⟩
    · exact zx _ ⟨e, he, rfl⟩
    · exact zy _ ⟨e, he, rfl⟩
  let L : (O → ZMod 2) →ₗ[ZMod 2] (O ⊕ Y → ZMod 2) :=
    LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj i) fun _ ↦ 0)
  let P : (Y → ZMod 2) →ₗ[ZMod 2] (O ⊕ Y → ZMod 2) :=
    LinearMap.pi (Sum.elim (fun _ ↦ 0) fun i ↦ LinearMap.proj i)
  have left : U ≤ (Submodule.span (ZMod 2) (light W)).comap L := by
    refine (h _).trans (Submodule.span_le.mpr ?_)
    rintro x ⟨mem, small⟩
    have sub : support (L x) ⊆ Sum.inl '' support x := by
      rintro (i | i) hi
      · exact ⟨i, hi, rfl⟩
      · exact (hi rfl).elim
    have eq : L x = Sum.elim x 0 := funext fun i ↦ by cases i <;> rfl
    exact Submodule.subset_span (show L x ∈ light W from
      ⟨eq.symm ▸ join x mem 0 V.zero_mem,
        (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (Set.toFinite _)).trans small)⟩)
  have right : V ≤ (Submodule.span (ZMod 2) (light W)).comap P := by
    refine (k _).trans (Submodule.span_le.mpr ?_)
    rintro x ⟨mem, small⟩
    have sub : support (P x) ⊆ Sum.inr '' support x := by
      rintro (i | i) hi
      · exact (hi rfl).elim
      · exact ⟨i, hi, rfl⟩
    have eq : P x = Sum.elim (0 : O → ZMod 2) x := funext fun i ↦ by cases i <;> rfl
    exact Submodule.subset_span (show P x ∈ light W from
      ⟨eq.symm ▸ join 0 U.zero_mem x mem,
        (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (Set.toFinite _)).trans small)⟩)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨mem, zero⟩ := mem_cut.mp hz
  let x := read (ZMod 2) (Sum.map Sum.inl Sum.inl) z
  let y := read (ZMod 2) (Sum.map Sum.inr Sum.inr) z
  have hx : marks E O x ∈ U := by
    refine ⟨x, mem_cut.mpr ⟨mem.1, ?_⟩, rfl⟩
    rintro _ ⟨e, he, rfl⟩
    exact zero _ ⟨.inl e, he, rfl⟩
  have hy : marks X Y y ∈ V := by
    refine ⟨y, mem_cut.mpr ⟨mem.2, ?_⟩, rfl⟩
    rintro _ ⟨e, he, rfl⟩
    exact zero _ ⟨.inr e, he, rfl⟩
  have eq : marks (E ⊕ X) (O ⊕ Y) z = L (marks E O x) + P (marks X Y y) := by
    funext i
    cases i with
    | inl i => exact (add_zero _).symm
    | inr i => exact (zero_add _).symm
  rw [eq]
  exact Submodule.add_mem _ (left hx) (right hy)

end ReadoutLemmas

/-- Lemma 6.7 (Readout calculus). The pair bound characterizes pair generation of a
readout. Products, pins, summing outputs and equating and dropping them preserve pair
generation. A nearby pair-generating relation gives a display close on both the
physical space and its kernel. -/
theorem readoutCalculus {O : Type} [Fintype O] :
    (∀ D : Display E O, D.PairBound ↔ GraphicReadouts.PairGenerating D.readout) ∧
    (∀ {X O' : Type} [Fintype X] [Fintype O'] (S : ReadoutRelation E O)
      (S' : ReadoutRelation X O'), GraphicReadouts.PairGenerating S → GraphicReadouts.PairGenerating S' →
        GraphicReadouts.PairGenerating (relationProduct S S')) ∧
    (∀ S : ReadoutRelation E O, GraphicReadouts.PairGenerating S → ∀ o : O, GraphicReadouts.PairGenerating (pinned S {.inr o})) ∧
    (∀ S : ReadoutRelation E (O ⊕ Fin 2), GraphicReadouts.PairGenerating S →
      GraphicReadouts.PairGenerating (sumOutputs S) ∧ GraphicReadouts.PairGenerating (equateAndDrop S)) ∧
    (∀ (D : Display E O) (S : ReadoutRelation E O) (b : ℕ),
      GraphicReadouts.PairGenerating S → dist D.readout S ≤ b → ∃ D' : Display E O, D'.PairBound ∧
        dist D.T D'.T ≤ b ∧ dist D.physicalKernel D'.physicalKernel ≤ b) := by
  refine ⟨readoutCalculus_aux_criterion, fun S R ↦ readoutCalculus_aux_product S R,
    readoutCalculus_aux_pin, readoutCalculus_aux_sum, ?_⟩
  intro D S b gen near
  obtain ⟨D', pairs, dom, ker, _⟩ := readoutCalculus_aux_extract D S b gen near
  exact ⟨D', pairs, dom, ker⟩

end GroupOptimization.DeltaModularIP
end
